/-
Tests for the morphisms of type DA bimodules.
-/
import Canon.FurtherTheory.BimoduleHomotopy
import Canon.Lemmas.BorderedKnot.Duality.BarWords
import Canon.Lemmas.BorderedKnot.Duality.Convolution
import Canon.Published2.DABimodule.Morphism

/-!
# Tests for the morphisms of type DA bimodules

* The operations of a type DA bimodule are a morphism, and so is the identity. A family which does
  not look at its inputs is none, nor is one with outputs outside the idempotents of its generators.
* The composite of two morphisms and the differential of a morphism are morphisms.
* Composition is associative, and the identity is neutral.
* The differential squares to zero, is a derivation of composition and vanishes on the identity.
* The structure equation of a type DA bimodule is an equation for its operations as a morphism.
* Composition, identity and differential are those of the maps `FurtherTheory.DAMaps`, and the
  graded morphisms among these maps are morphisms.
-/

namespace Published2.DABimodule.MorphismSanity

open BorderedKnot SliceAlgebra DAOperations Coefficients

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y Z W : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The structure equation of a type DA bimodule in terms of morphisms. -/
theorem relation_eq (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    X.relation = boundary (X := X) (Y := X) X.op + comp (Y := X) X.op X.op :=
  rfl

/-- The operations of a type DA bimodule are a morphism. -/
theorem op_mem (hX : X.IsDABimodule) : X.op ∈ morphisms X X := by
  refine fun x as y => ⟨hX.incoming x as y, ?_⟩
  rw [idempotent, idem_mul_of_left fun b hb => (hX.outgoing x as y b hb).1]
  exact mul_idem_of_right fun b hb => (hX.outgoing x as y b hb).2

/-- Idempotents are idempotent. -/
theorem idempotent_mul_self {m k : ℕ} {S : Finset ℕ} (s : IdemState m k) :
    (idempotent s : SliceAlgebra m k S) * idempotent s = idempotent s := by
  refine idem_mul_of_left fun p hp => ?_
  by_contra hne
  refine hp (Finsupp.single_eq_of_ne fun he => hne ?_)
  rw [he]
  rfl

/-- A value of a morphism is fixed by the idempotents of its generators. -/
theorem idem_mul {h : MapFamily X Y} (hh : h ∈ morphisms X Y) (x as y) :
    idempotent (X.left x) * h x as y = h x as y ∧ h x as y * idempotent (Y.left y) = h x as y := by
  have h2 := (hh x as y).2
  constructor
  · rw [← h2, ← mul_assoc, ← mul_assoc, idempotent_mul_self]
  · rw [← h2, mul_assoc, idempotent_mul_self]

/-- The composite of two morphisms is a morphism. -/
theorem comp_mem {f : MapFamily X Y} {g : MapFamily Y Z} (hf : f ∈ morphisms X Y)
    (hg : g ∈ morphisms Y Z) : comp g f ∈ morphisms X Z := by
  intro x as z
  constructor
  · intro hne
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [← List.take_append_drop j as]
    exact Duality.composable_append_iff.2 ⟨_, (hf _ _ _).1 (left_ne_zero_of_mul hy),
      (hg _ _ _).1 (right_ne_zero_of_mul hy)⟩
  · simp only [comp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, (idem_mul hf _ _ _).1, mul_assoc, (idem_mul hg _ _ _).2]

/-- The identity is a morphism. -/
theorem identity_mem : identity X ∈ morphisms X X := by
  intro x as y
  unfold identity
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => rfl, by rw [idempotent_mul_self, idempotent_mul_self]⟩
  · simp

/-- An idempotent is not zero. -/
theorem idempotent_ne_zero {m k : ℕ} {S : Finset ℕ} (s : IdemState m k) :
    (idempotent s : SliceAlgebra m k S) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun a => coeff a (PureElement.idem s)) h0
  exact one_ne_zero
    ((Finsupp.single_eq_same (a := PureElement.idem s) (b := (1 : ZMod 2))).symm.trans h1)

open Classical in
/-- A family which takes each generator to itself, whatever its inputs are, is not a morphism: some
inputs do not fit the generator. -/
theorem constant_not_mem (x : X.Gen) {s : IdemState m₁ k₁} (hs : s ≠ X.right x) :
    (fun x _ y => if x = y then idempotent (X.left x) else 0 : MapFamily X X) ∉ morphisms X X := by
  intro h
  refine hs (((h x [PureElement.idem s] x).1 ?_).1)
  simpa using idempotent_ne_zero _

open Classical in
/-- A family which takes each generator to its multiple by a fixed idempotent is not a morphism,
when a generator has another idempotent. -/
theorem idempotent_not_mem (x : X.Gen) {s : IdemState m₂ k₂} (hs : s ≠ X.left x) :
    (fun x as y => if as = [] ∧ x = y then idempotent s else 0 : MapFamily X X) ∉
      morphisms X X := by
  intro h
  have h1 := (h x [] x).2
  have h2 : PureElement.mul (PureElement.idem (S := S₂) (X.left x)) (PureElement.idem s) =
      none := by
    refine Option.eq_none_iff_forall_ne_some.2 fun r hr => hs ?_
    exact (PureElement.of_mul_eq_some hr).1.symm
  have h3 : idempotent (X.left x) * (idempotent s : SliceAlgebra m₂ k₂ S₂) = 0 := by
    rw [idempotent, idempotent, mul_def, mulHom_basisElem, h2]
    rfl
  simp only [and_self, if_true, h3, zero_mul] at h1
  exact idempotent_ne_zero _ h1.symm

/-- The identity is neutral on the left. -/
theorem identity_comp {f : MapFamily X Y} (hf : f ∈ morphisms X Y) : comp (identity Y) f = f := by
  classical
  funext x as y
  unfold comp
  rw [Finset.sum_eq_single as.length, Finset.sum_eq_single y]
  · rw [List.take_length, List.drop_length, identity, if_pos ⟨rfl, rfl⟩]
    exact (idem_mul hf _ _ _).2
  · intro z _ hz
    rw [identity, if_neg fun h => hz h.2, mul_zero]
  · simp
  · intro j hj hne
    have hd : as.drop j ≠ [] := fun h0 => by
      have h1 := List.drop_eq_nil_iff.1 h0
      have h2 := Finset.mem_range.1 hj
      omega
    exact Finset.sum_eq_zero fun z _ => by rw [identity, if_neg fun h => hd h.1, mul_zero]
  · simp

/-- The identity is neutral on the right. -/
theorem comp_identity {f : MapFamily X Y} (hf : f ∈ morphisms X Y) : comp f (identity X) = f := by
  classical
  funext x as y
  unfold comp
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single x]
  · rw [List.take_zero, List.drop_zero, identity, if_pos ⟨rfl, rfl⟩]
    exact (idem_mul hf _ _ _).1
  · intro z _ hz
    rw [identity, if_neg fun h => hz h.2.symm, zero_mul]
  · simp
  · intro j hj hne
    have hd : as.take j ≠ [] := fun h0 => by
      rcases List.take_eq_nil_iff.1 h0 with h1 | h1
      · exact hne h1
      · have h2 := Finset.mem_range.1 hj
        simp [h1] at h2
        exact hne h2
    exact Finset.sum_eq_zero fun z _ => by rw [identity, if_neg fun h => hd h.1, zero_mul]
  · simp

/-- Composition is associative. -/
theorem comp_assoc (h : MapFamily Z W) (g : MapFamily Y Z) (f : MapFamily X Y) :
    comp h (comp g f) = comp (comp h g) f := by
  funext x as w
  let T : ℕ → ℕ → SliceAlgebra m₂ k₂ S₂ := fun i j => ∑ y : Y.Gen, ∑ z : Z.Gen,
    f x (as.take i) y * g y ((as.drop i).take (j - i)) z * h z (as.drop j) w
  have h1 : comp h (comp g f) x as w =
      ∑ j ∈ Finset.range (as.length + 1), ∑ i ∈ Finset.range (j + 1), T i j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ as.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [comp, Finset.sum_mul, List.length_take, min_eq_left hj']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Finset.sum_comm]
    simp only [T, List.take_take, min_eq_left hi', List.drop_take]
  have h2 : comp (comp h g) f x as w =
      ∑ i ∈ Finset.range (as.length + 1), ∑ k ∈ Finset.range (as.length - i + 1), T i (i + k) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [comp, Finset.mul_sum, List.length_drop]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [T, List.drop_drop, Nat.add_sub_cancel_left, mul_assoc]
  rw [h1, h2]
  clear_value T
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_sigma, Finset.mem_range] at hab ⊢
  · omega
  · omega
  · rw [Nat.add_sub_cancel' (by omega)]
  · rw [Nat.add_sub_cancel_left]
  · rw [Nat.add_sub_cancel' (by omega)]

/-- The part of the differential which comes from the algebras in terms of the bar differential. -/
theorem boundary_apply (h : MapFamily X Y) (x as y) : boundary h x as y =
    Duality.boundary (fun (_ : Unit) w (_ : Unit) => h x w y) () as () := by
  have hext : ∀ (f : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂) (a : SliceAlgebra m₁ k₁ S₁),
      toFinsupp (extend f a) = spread (fun b => toFinsupp (f b)) (toFinsupp a) := fun f a => by
    induction a using SliceAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single p r => simp [map_smul, spread, Finsupp.linearCombination_single]
  refine toFinsupp.injective ?_
  simp only [boundary, Duality.boundary, map_add, Duality.evalAt_eq_spread, barD,
    spread_dList_eq_sum, spread_pList_eq_sum, hext, map_sum]
  simp only [diffCoef, mulCoef, mul_def, mulHom_basisElem]
  abel

/-- The part of the differential which comes from the algebras squares to zero. -/
theorem boundary_boundary (h : MapFamily X Y) : boundary (boundary h) = 0 := by
  funext x as y
  have h1 : ∀ v, Duality.evalAt (fun (_ : Unit) w (_ : Unit) => boundary h x w y) () () v =
      SliceAlgebra.differential (Duality.evalAt (fun (_ : Unit) w (_ : Unit) => h x w y) () () v) +
        Duality.evalAt (fun (_ : Unit) w (_ : Unit) => h x w y) () ()
          (spread (barD mulCoef diffCoef) v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => 
      simp only [map_add, hu, hv]
      abel
    | single w r => 
      simp [Duality.evalAt, boundary_apply, Duality.boundary, spread]
  rw [boundary_apply]
  unfold Duality.boundary
  rw [h1, Duality.spread_barD_barD, map_zero, add_zero]
  change SliceAlgebra.differential (boundary h x as y) + _ = 0
  rw [boundary_apply]
  unfold Duality.boundary
  rw [map_add, SliceAlgebra.differential_differential, zero_add]
  exact ZModModule.add_self _

/-- The part of the differential which comes from the algebras is a derivation. -/
theorem boundary_comp (g : MapFamily Y Z) (f : MapFamily X Y) :
    boundary (comp g f) = comp (boundary g) f + comp g (boundary f) := by
  funext x as z
  have h1 : (fun (_ : Unit) w (_ : Unit) => comp g f x w z) = ∑ y : Y.Gen, Duality.compose
      (fun (_ : Unit) w (_ : Unit) => f x w y) (fun (_ : Unit) w (_ : Unit) => g y w z) := by
    funext _ w _
    simp only [comp, Finset.sum_apply, Duality.compose, splitSum_eq_sum, Finset.univ_unique,
      Finset.sum_singleton]
    exact Finset.sum_comm
  have h2 : ∀ φ : Y.Gen → Duality.Family Unit m₂ k₂ S₂ m₁ k₁ S₁,
      Duality.boundary (∑ y, φ y) = ∑ y, Duality.boundary (φ y) := fun φ =>
    map_sum (AddMonoidHom.mk' Duality.boundary Duality.boundary_add) φ _
  rw [boundary_apply, h1, h2]
  simp only [Duality.boundary_compose]
  simp only [Finset.sum_apply, Pi.add_apply, comp, boundary_apply, Duality.compose, splitSum_eq_sum,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_comm]
  congr 1
  exact Finset.sum_comm

/-- The coefficients have characteristic two. -/
theorem add_self (h : MapFamily X Y) : h + h = 0 := by
  funext x as y
  exact ZModModule.add_self _

/-- The part of the differential which comes from the algebras is additive. -/
theorem boundary_add (h h' : MapFamily X Y) : boundary (h + h') = boundary h + boundary h' := by
  funext x as y
  have h1 := congrFun (congrFun (congrFun (Duality.boundary_add
    (fun (_ : Unit) w (_ : Unit) => h x w y) (fun (_ : Unit) w (_ : Unit) => h' x w y)) ()) as) ()
  simp only [Pi.add_apply, boundary_apply] at h1 ⊢
  exact h1

/-- Composition is additive in the morphism that acts first. -/
theorem comp_add (g : MapFamily Y Z) (f f' : MapFamily X Y) :
    comp g (f + f') = comp g f + comp g f' := by
  funext x as z
  simp only [comp, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Composition is additive in the morphism that acts second. -/
theorem add_comp (g g' : MapFamily Y Z) (f : MapFamily X Y) :
    comp (g + g') f = comp g f + comp g' f := by
  funext x as z
  simp only [comp, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The structure equation. -/
theorem boundary_op (hX : X.IsDABimodule) :
    boundary (X := X) (Y := X) X.op = comp (Y := X) X.op X.op := by
  have h1 : boundary (X := X) (Y := X) X.op + comp (Y := X) X.op X.op = 0 := by
    rw [← relation_eq]
    funext x as y
    exact hX.structure_eq x as y
  rw [← add_zero (boundary _), ← add_self (comp (Y := X) X.op X.op), ← add_assoc, h1, zero_add]

/-- The morphisms form a complex. -/
theorem differential_differential (hX : X.IsDABimodule) (hY : Y.IsDABimodule) (h : MapFamily X Y) :
    differential (differential h) = 0 := by
  unfold differential
  simp only [boundary_add, boundary_comp, boundary_boundary, boundary_op hX, boundary_op hY,
    comp_add, add_comp, comp_assoc]
  generalize comp (boundary h) X.op = a, comp (comp h X.op) X.op = b, comp (comp Y.op h) X.op = c,
    comp Y.op (boundary h) = d, comp (comp Y.op Y.op) h = e
  have h2 : 0 + (a + b) + (e + d) + (a + b + c) + (d + c + e) =
      (a + a) + (b + b) + (c + c) + (d + d) + (e + e) := by abel
  simpa only [add_self, add_zero] using h2

/-- The differential is a derivation. -/
theorem differential_comp (g : MapFamily Y Z) (f : MapFamily X Y) :
    differential (comp g f) = comp (differential g) f + comp g (differential f) := by
  unfold differential
  simp only [boundary_comp, comp_add, add_comp, comp_assoc]
  generalize comp (comp g Y.op) f = a, comp (boundary g) f = b, comp g (boundary f) = c,
    comp (comp g f) X.op = d, comp (comp Z.op g) f = e
  have h2 : b + a + e + (c + d + a) = b + c + d + e + (a + a) := by abel
  rw [h2, add_self, add_zero]

/-- The part of the differential which comes from the algebras is a morphism. -/
theorem boundary_mem {h : MapFamily X Y} (hh : h ∈ morphisms X Y) :
    boundary h ∈ morphisms X Y := by
  classical
  have hl : ∀ (x y) (v : List (PureElement m₁ k₁ S₁) →₀ ZMod 2),
      idempotent (X.left x) * Duality.evalAt (fun (_ : Unit) w (_ : Unit) => h x w y) () () v *
        idempotent (Y.left y) =
          Duality.evalAt (fun (_ : Unit) w (_ : Unit) => h x w y) () () v := by
    intro x y v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, mul_add, add_mul, hu, hv]
    | single w r =>
      obtain rfl | rfl : r = 0 ∨ r = 1 := by decide +revert
      · simp
      · simp [Duality.evalAt, (hh x w y).2]
  intro x as y
  rw [boundary_apply]
  unfold Duality.boundary
  refine ⟨fun hne => ?_, ?_⟩
  · by_cases h0 : h x as y = 0
    · have h1 : Duality.evalAt (fun (_ : Unit) w (_ : Unit) => h x w y) () ()
          (barD mulCoef diffCoef as) ≠ 0 := by
        intro h1
        exact hne (by simp [h1, h0])
      obtain ⟨w, hw, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have h2 := (hh x w y).1 fun h3 => hw' (by simp [h3])
      rcases Finset.mem_union.1 (Finsupp.support_add hw) with h4 | h4
      · obtain ⟨p, a, r, j, b, rfl, rfl, hj⟩ := Duality.exists_of_mem_dList h4
        obtain ⟨hl, hr, -⟩ := PureElement.of_deriv_eq_some hj
        exact Duality.composable_replace h2 fun z z' hz => by simpa [Composable, hl, hr] using hz
      · obtain ⟨p, a, b, r, c, rfl, rfl, hc⟩ := Duality.exists_of_mem_pList h4
        obtain ⟨h5, -, hl, hr, -⟩ := PureElement.of_mul_eq_some hc
        exact Duality.composable_replace h2 fun z z' hz =>
          ⟨hl.symm.trans hz.1, h5.symm, hr.symm.trans hz.2⟩
    · exact (hh x as y).1 h0
  · rw [mul_add, add_mul, hl]
    congr 1
    have h1 := congrArg SliceAlgebra.differential (hh x as y).2
    rwa [differential_mul, differential_mul, idempotent, idempotent, differential_idem,
      differential_idem, zero_mul, zero_add, mul_zero, add_zero] at h1

/-- The differential of a morphism is a morphism. -/
theorem differential_mem (hX : X.IsDABimodule) (hY : Y.IsDABimodule) {h : MapFamily X Y}
    (hh : h ∈ morphisms X Y) : differential h ∈ morphisms X Y :=
  add_mem (add_mem (boundary_mem hh) (comp_mem (op_mem hX) hh)) (comp_mem hh (op_mem hY))

/-- The part of the differential which comes from the algebras is zero on the identity. -/
theorem boundary_identity : boundary (identity X) = 0 := by
  funext x as y
  have h1 : ∀ bs : List (PureElement m₁ k₁ S₁), bs ≠ [] → identity X x bs y = 0 := fun bs hbs => by
    rw [identity, if_neg fun h => hbs h.1]
  have h2 : ∀ (l : PureElement m₁ k₁ S₁ → List (PureElement m₁ k₁ S₁)) (c : SliceAlgebra m₁ k₁ S₁),
      (∀ b, l b ≠ []) → extend (fun b => identity X x (l b) y) c = 0 := fun l c hl => by
    have h3 : extend (fun b => identity X x (l b) y) = 0 :=
      ext_basisElem fun b => by rw [extend_basisElem, h1 _ (hl b), LinearMap.zero_apply]
    rw [h3, LinearMap.zero_apply]
  unfold boundary
  rw [Finset.sum_eq_zero fun j _ => h2 _ _ fun b h0 => ?_,
    Finset.sum_eq_zero fun j _ => h2 _ _ fun b => by simp]
  · unfold identity
    split_ifs
    · simp [idempotent, differential_idem]
    · simp
  · have h4 := congrArg List.length h0
    rw [List.length_set] at h4
    exact absurd j.2 (by simp [h4])

/-- The identity is a homomorphism: its differential is zero. -/
theorem differential_identity (hX : X.IsDABimodule) : differential (identity X) = 0 := by
  rw [differential, boundary_identity, identity_comp (op_mem hX), comp_identity (op_mem hX),
    zero_add]
  exact add_self _

/-- The composition is that of `FurtherTheory.DAMaps`, where the map that acts first is written
first. -/
theorem comp_eq (g : MapFamily Y Z) (f : MapFamily X Y) :
    comp g f = FurtherTheory.DAMaps.comp f g :=
  rfl

/-- The identity is that of `FurtherTheory.DAMaps`. -/
theorem identity_eq : identity X = FurtherTheory.DAMaps.id X :=
  rfl

/-- The differential is that of `FurtherTheory.DAMaps`. -/
theorem differential_eq (h : MapFamily X Y) :
    differential h = FurtherTheory.DAMaps.differential h := by
  funext x as y
  exact add_assoc _ _ _

/-- Graded morphisms, of any degree, are morphisms. -/
theorem mem_of_isMorphism {d : ℤ} {f : MapFamily X Y} (hf : FurtherTheory.DAMaps.IsMorphism d f) :
    f ∈ morphisms X Y := by
  refine fun x as y => ⟨fun hne => ?_, ?_⟩
  · by_contra h0
    exact hne (toFinsupp.injective (Finsupp.ext fun b => by_contra fun hb =>
      h0 (hf x as y b hb).2.1))
  · rw [idempotent, idem_mul_of_left fun b hb => (hf x as y b hb).1.1]
    exact mul_idem_of_right fun b hb => (hf x as y b hb).1.2

end Published2.DABimodule.MorphismSanity
