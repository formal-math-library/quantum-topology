import Canon.Topology.Knot.Khovanov.ArcAlgebra.Basic

noncomputable section

open scoped TensorProduct Classical
open PiTensorProduct

namespace ArcAlgebra.Sanity

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- The unique crossingless matching of `0` points. -/
def none0 : CrossinglessMatching 0 where
  pair := id
  involutive := fun _ => rfl
  pair_ne := fun i => i.elim0
  noncrossing := fun i => i.elim0

instance : Unique (CrossinglessMatching 0) where
  default := none0
  uniq _ := CrossinglessMatching.ext (funext fun i => i.elim0)

instance (s : Setoid (Fin (2 * 0))) : IsEmpty (Quotient s) := ⟨fun q => q.out.elim0⟩

/-- The crossingless matching `(0 1)` of `2` points. -/
def arc1 : CrossinglessMatching 1 where
  pair := Fin.rev
  involutive := Fin.rev_rev
  pair_ne := by decide
  noncrossing := by decide

/-- The crossingless matching `(0 1)(2 3)` of `4` points. -/
def cups2 : CrossinglessMatching 2 where
  pair := (![1, 0, 3, 2] : Fin 4 → Fin 4)
  involutive := fun x => by revert x; decide
  pair_ne := by decide
  noncrossing := by decide

/-- The crossingless matching `(0 3)(1 2)` of `4` points. -/
def nest2 : CrossinglessMatching 2 where
  pair := Fin.rev
  involutive := Fin.rev_rev
  pair_ne := by decide
  noncrossing := by decide

lemma subsingleton_of_forall {m : ℕ} {r : Fin m → Fin m → Prop}
    (h : ∀ i j, Relation.EqvGen r i j) : Subsingleton (Quotient (Relation.EqvGen.setoid r)) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun i j => Quotient.sound (h i j)⟩

lemma eqvGen_fin2 {r : Fin 2 → Fin 2 → Prop} (h1 : r 0 1) (i j : Fin 2) :
    Relation.EqvGen r i j := by
  have h : ∀ k, Relation.EqvGen r 0 k := by
    intro k
    fin_cases k
    · exact .refl _
    · exact .rel _ _ h1
  exact .trans _ _ _ (.symm _ _ (h i)) (h j)

lemma eqvGen_fin4 {r : Fin 4 → Fin 4 → Prop} (h1 : r 0 1) (h2 : r 1 2) (h3 : r 2 3)
    (i j : Fin 4) : Relation.EqvGen r i j := by
  have h : ∀ k, Relation.EqvGen r 0 k := by
    intro k
    fin_cases k
    · exact .refl _
    · exact .rel _ _ h1
    · exact .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)
    · exact .trans _ _ _ (.trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)) (.rel _ _ h3)
  exact .trans _ _ _ (.symm _ _ (h i)) (h j)

instance : Subsingleton (Quotient (arc1.circles arc1)) :=
  subsingleton_of_forall (eqvGen_fin2 (by decide))

instance : Subsingleton (Quotient (contractionComponents arc1 arc1 arc1)) :=
  subsingleton_of_forall (eqvGen_fin2 (by decide))

instance : Nonempty (Quotient (arc1.circles arc1)) := ⟨Quotient.mk _ (0 : Fin 2)⟩

instance : Subsingleton (Quotient (nest2.circles cups2)) :=
  subsingleton_of_forall (eqvGen_fin4 (by decide) (by decide) (by decide))

instance : Subsingleton (Quotient (cups2.circles nest2)) :=
  subsingleton_of_forall (eqvGen_fin4 (by decide) (by decide) (by decide))

instance : Subsingleton (Quotient (contractionComponents cups2 nest2 cups2)) :=
  subsingleton_of_forall (eqvGen_fin4 (by decide) (by decide) (by decide))

instance : Nonempty (Quotient (nest2.circles cups2)) := ⟨Quotient.mk _ (0 : Fin 4)⟩

instance : Nonempty (Quotient (cups2.circles nest2)) := ⟨Quotient.mk _ (0 : Fin 4)⟩

/-- The crossingless matching `(0 3)(1 2)(4 5)` of `6` points. -/
def a3 : CrossinglessMatching 3 where
  pair := (![3, 2, 1, 0, 5, 4] : Fin 6 → Fin 6)
  involutive := fun x => by revert x; decide
  pair_ne := by decide
  noncrossing := by decide

/-- The crossingless matching `(0 1)(2 5)(3 4)` of `6` points. -/
def b3 : CrossinglessMatching 3 where
  pair := (![1, 0, 5, 4, 3, 2] : Fin 6 → Fin 6)
  involutive := fun x => by revert x; decide
  pair_ne := by decide
  noncrossing := by decide

/-- The crossingless matching `(0 5)(1 4)(2 3)` of `6` points. -/
def c3 : CrossinglessMatching 3 where
  pair := Fin.rev
  involutive := Fin.rev_rev
  pair_ne := by decide
  noncrossing := by decide

lemma chain6 {r : Fin 6 → Fin 6 → Prop} (p : Fin 6 → Fin 6) (h0 : p 0 = 0)
    (hs : ∀ i : Fin 5, r (p i.castSucc) (p i.succ)) (hsurj : ∀ k, ∃ i, p i = k) (i j : Fin 6) :
    Relation.EqvGen r i j := by
  have h : ∀ m : Fin 6, Relation.EqvGen r 0 (p m) := by
    intro m
    induction m using Fin.induction with
    | zero => rw [h0]; exact .refl _
    | succ m ih => exact .trans _ _ _ ih (.rel _ _ (hs m))
  obtain ⟨x, rfl⟩ := hsurj i
  obtain ⟨y, rfl⟩ := hsurj j
  exact .trans _ _ _ (.symm _ _ (h x)) (h y)

instance : Subsingleton (Quotient (b3.circles c3)) :=
  subsingleton_of_forall (chain6 ![0, 1, 4, 3, 2, 5] rfl (by decide) (by decide))

instance : Subsingleton (Quotient (a3.circles b3)) :=
  subsingleton_of_forall (chain6 ![0, 3, 4, 5, 2, 1] rfl (by decide) (by decide))

instance : Subsingleton (Quotient (a3.circles c3)) :=
  subsingleton_of_forall (chain6 ![0, 3, 2, 1, 4, 5] rfl (by decide) (by decide))

instance : Subsingleton (Quotient (contractionComponents c3 b3 a3)) :=
  subsingleton_of_forall (chain6 ![0, 3, 2, 1, 4, 5] rfl (by decide) (by decide))

instance : Nonempty (Quotient (b3.circles c3)) := ⟨Quotient.mk _ (0 : Fin 6)⟩

instance : Nonempty (Quotient (a3.circles b3)) := ⟨Quotient.mk _ (0 : Fin 6)⟩

instance : Nonempty (Quotient (a3.circles c3)) := ⟨Quotient.mk _ (0 : Fin 6)⟩

/-- The circle of `W(a)a` through the point `0`, for the matching `(0 1)`. -/
def q1 : Quotient (arc1.circles arc1) := Quotient.mk _ (0 : Fin 2)

/-- The circle `{0, 1}` of `W(a)a`, `a = (01)(23)`. -/
def q0 : Quotient (cups2.circles cups2) := Quotient.mk _ (0 : Fin 4)

/-- The circle `{2, 3}` of `W(a)a`, `a = (01)(23)`. -/
def q2 : Quotient (cups2.circles cups2) := Quotient.mk _ (2 : Fin 4)

lemma q_cases (q : Quotient (cups2.circles cups2)) : q = q0 ∨ q = q2 := by
  refine Quotient.inductionOn q fun i => ?_
  have h : ∀ i : Fin 4, (i = 0 ∨ cups2.pair i = 0) ∨ (i = 2 ∨ cups2.pair i = 2) := by decide
  rcases h i with (h | h) | (h | h)
  · left; subst h; rfl
  · left; apply Quotient.sound; show Relation.EqvGen _ _ _; exact .rel _ _ (Or.inl h)
  · right; subst h; rfl
  · right; apply Quotient.sound; show Relation.EqvGen _ _ _; exact .rel _ _ (Or.inl h)

lemma q0_ne_q2 : q0 ≠ q2 := by
  intro h
  have h' : Relation.EqvGen (fun i j => cups2.pair i = j ∨ cups2.pair i = j) (0 : Fin 4) 2 :=
    Quotient.exact h
  have key : ∀ i : Fin 4, (cups2.pair i).val / 2 = i.val / 2 := by decide
  have inv : ∀ i j, Relation.EqvGen (fun i j => cups2.pair i = j ∨ cups2.pair i = j) i j →
      i.val / 2 = j.val / 2 := by
    intro i j hij
    induction hij with
    | rel x y hxy => rcases hxy with rfl | rfl <;> exact (key x).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact absurd (inv _ _ h') (by decide)

lemma card_q : Nat.card (Quotient (cups2.circles cups2)) = 2 :=
  Nat.card_eq_two_iff.2 ⟨q0, q2, q0_ne_q2, Set.eq_univ_of_forall fun q => by
    rcases q_cases q with rfl | rfl <;> simp⟩

lemma card_fiber {α β : Type*} [Subsingleton β] (f : α → β) (K : β) :
    Nat.card {x // f x = K} = Nat.card α :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)

lemma mergeAlong_tprod {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) (x : ι → A) :
    mergeAlong R A f (tprod R x) =
      ∏ i, singleAlgHom (R := R) (A := fun _ : κ => A) (f i) (x i) := by
  simp [mergeAlong]

lemma mergeAlong_one {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) :
    mergeAlong R A f 1 = 1 := by
  conv_lhs => rw [PiTensorProduct.one_def]
  rw [mergeAlong_tprod]
  exact Finset.prod_eq_one fun i _ => map_one _

/-- Agreement: for Khovanov's `A = DualNumber R`, `mergeAlong` is the existing merge map
`Khovanov.mulAlong` of the Khovanov cube. -/
theorem mergeAlong_dualNumber {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) :
    mergeAlong R (DualNumber R) f = Khovanov.mulAlong R f :=
  rfl

lemma singleAlgHom_eq_tprod {κ : Type*} [Subsingleton κ] [DecidableEq κ] (i : κ) (z : A) :
    singleAlgHom (R := R) (A := fun _ : κ => A) i z = ⨂ₜ[R] _, z := by
  rw [singleAlgHom_apply]
  congr 1
  funext j
  rw [Subsingleton.elim j i]
  simp

lemma productMap_comm {S : Type*} [CommSemiring S] [Algebra R S] (f g : A →ₐ[R] S)
    (t : A ⊗[R] A) :
    Algebra.TensorProduct.productMap f g (TensorProduct.comm R A A t) =
      Algebra.TensorProduct.productMap g f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

lemma outCircle_eq {n : ℕ} (c b a : CrossinglessMatching n)
    [Subsingleton (Quotient (contractionComponents c b a))] {s s' : Setoid (Fin (2 * n))}
    (x : Quotient s) (y : Quotient s') : outCircle c b a x = outCircle c b a y := by
  unfold outCircle
  rw [Subsingleton.elim (Quotient.mk (contractionComponents c b a) x.out) (Quotient.mk _ y.out)]

lemma mul_single_single {n : ℕ} (Δ : A →ₗ[R] A ⊗[R] A) (c b a : CrossinglessMatching n)
    (x : Summand R A c b) (y : Summand R A b a) :
    mul Δ (single R A c b x) (single R A b a y) = single R A c a (mulSummand Δ c b b a x y) := by
  simp [mul, single]

/-- `A⁰ = R`: in `A⁰ = _∅(A⁰)_∅ = A^{⊗0} = R` the product of `r · 1` and `s · 1` is
`(r s) · 1`, and the unit `Σ_a 1_a` is `1`. -/
theorem mul_zero_smul (Δ : A →ₗ[R] A ⊗[R] A) (r s : R) :
    mul Δ (single R A none0 none0 (r • 1)) (single R A none0 none0 (s • 1)) =
      single R A none0 none0 ((r * s) • 1) ∧
    one R A 0 = single R A none0 none0 1 := by
  refine ⟨?_, by rw [one, finsum_unique]; rfl⟩
  have hC : contractionElement Δ none0 none0 none0 none0 = 1 := by
    rw [contractionElement, Finset.univ_eq_empty, Finset.prod_empty]
  have h1 : mulSummand Δ none0 none0 none0 none0 1 1 = 1 := by
    simp only [mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.mulRight_apply, mergeAlong_one, one_mul, hC]
  rw [mul_single_single]
  congr 1
  simp only [map_smul, LinearMap.smul_apply, h1, smul_smul, mul_comm]

/-- `n = 1`: `_a(A¹)_a = A` (one circle), and the product is the multiplication of `A`: the
contraction surface is a pair of pants, genus `0`, with no handle and no comultiplication. -/
theorem mul_arc1 (Δ : A →ₗ[R] A ⊗[R] A) (x y : A) :
    mul Δ (single R A arc1 arc1 (⨂ₜ[R] _, x)) (single R A arc1 arc1 (⨂ₜ[R] _, y)) =
      single R A arc1 arc1 (⨂ₜ[R] _, x * y) := by
  have hg : ∀ K, genus arc1 arc1 arc1 arc1 K = 0 := by
    intro K
    rw [genus]
    simp only [card_fiber]
    simp only [Nat.card_unique]
    norm_num [Nat.card_eq_fintype_card]
  have hC : contractionElement Δ arc1 arc1 arc1 arc1 = 1 := by
    rw [contractionElement, Fintype.prod_subsingleton _ q1, if_pos (Subsingleton.elim _ _), hg,
      pow_zero, map_one]
  rw [mul_single_single]
  congr 1
  simp only [mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, mergeAlong_tprod, hC, mul_one]
  rw [Fintype.prod_subsingleton _ q1, Fintype.prod_subsingleton _ q1, ← map_mul,
    singleAlgHom_eq_tprod]

/-- `n = 2`, `a = (01)(23)`, `b = (03)(12)`: `1_{ab} · 1_{ba} ∈ _a(A²)_a = A ⊗ A` is `Δ(1)` placed
on the two circles of `W(a)a` (for cocommutative `Δ(1)`): the contraction surface is connected of
genus `0` from two circles to two, so the product is merged and then comultiplied. -/
theorem mul_cups_nest (Δ : A →ₗ[R] A ⊗[R] A) (hΔ : TensorProduct.comm R A A (Δ 1) = Δ 1) :
    mul Δ (single R A cups2 nest2 1) (single R A nest2 cups2 1) =
      single R A cups2 cups2 (Algebra.TensorProduct.productMap
        (singleAlgHom (R := R) (A := fun _ => A) q0)
        (singleAlgHom (R := R) (A := fun _ => A) q2) (Δ 1)) := by
  have hg : ∀ K, genus cups2 nest2 nest2 cups2 K = 0 := by
    intro K
    rw [genus]
    simp only [card_fiber]
    simp only [Nat.card_unique, card_q]
    norm_num [Nat.card_eq_fintype_card]
  have hC : contractionElement Δ cups2 nest2 nest2 cups2 =
      Algebra.TensorProduct.productMap (singleAlgHom (R := R) (A := fun _ => A) q0)
        (singleAlgHom (R := R) (A := fun _ => A) q2) (Δ 1) := by
    rw [contractionElement, Finset.prod_eq_mul (M := Summand R A cups2 cups2) q0 q2 q0_ne_q2
      (fun c _ hc => ((q_cases c).elim hc.1 hc.2).elim) (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    rcases q_cases (outCircle cups2 nest2 cups2 q0) with h | h
    · have hr : ∀ o : Quotient (cups2.circles cups2), outCircle cups2 nest2 cups2 o = q0 :=
        fun o => (outCircle_eq _ _ _ o q0).trans h
      rw [hr q0, hr q2, if_pos rfl, if_neg q0_ne_q2, hg, pow_zero, map_one, one_mul]
    · have hr : ∀ o : Quotient (cups2.circles cups2), outCircle cups2 nest2 cups2 o = q2 :=
        fun o => (outCircle_eq _ _ _ o q0).trans h
      rw [hr q0, hr q2, if_neg q0_ne_q2.symm, if_pos rfl, hg, pow_zero,
        map_one (singleAlgHom (R := R) (A := fun _ : Quotient (cups2.circles cups2) => A) q2),
        mul_one]
      conv_lhs => rw [← hΔ]
      rw [productMap_comm]
  rw [mul_single_single]
  congr 1
  simp only [mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, mergeAlong_one, one_mul, hC]

/-- `n = 3`, `a = (03)(12)(45)`, `b = (01)(25)(34)`, `c = (05)(14)(23)`: `W(c)b`, `W(b)a` and
`W(c)a` are one circle each, and the contraction surface is connected with `v = 6` points, so its
genus is `(2 + 3 - 3)/2 = 1`: the product carries the handle `m(Δ 1)` once. -/
theorem mul_genus_one (Δ : A →ₗ[R] A ⊗[R] A) (x y : A) :
    mul Δ (single R A c3 b3 (⨂ₜ[R] _, x)) (single R A b3 a3 (⨂ₜ[R] _, y)) =
      single R A c3 a3 (⨂ₜ[R] _, x * y * LinearMap.mul' R A (Δ 1)) := by
  have hg : ∀ K, genus c3 b3 b3 a3 K = 1 := by
    intro K
    rw [genus]
    simp only [card_fiber]
    simp only [Nat.card_unique]
    norm_num [Nat.card_eq_fintype_card]
  let o : Quotient (a3.circles c3) := Quotient.mk _ 0
  have hC : contractionElement Δ c3 b3 b3 a3 =
      singleAlgHom (R := R) (A := fun _ => A) o (LinearMap.mul' R A (Δ 1)) := by
    rw [contractionElement, Fintype.prod_subsingleton _ o, if_pos (Subsingleton.elim _ _), hg,
      pow_one]
  rw [mul_single_single]
  congr 1
  simp only [mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, mergeAlong_tprod, hC]
  rw [Fintype.prod_subsingleton _ (Quotient.mk _ 0), Fintype.prod_subsingleton _ (Quotient.mk _ 0),
    Subsingleton.elim (outCircle c3 b3 a3 _) o, Subsingleton.elim (outCircle c3 b3 a3 _) o,
    ← map_mul, ← map_mul, singleAlgHom_eq_tprod]

/-- `n = 2`, `a = b = c = (01)(23)`: a disconnected contraction surface, two components, each a
pair of pants of genus `0`. The product is componentwise, `(x₀ ⊗ x₂)(y₀ ⊗ y₂) = x₀y₀ ⊗ x₂y₂`
(hence `1_a 1_a = 1_a`), for every `Δ`. -/
theorem mul_cups_cups (Δ : A →ₗ[R] A ⊗[R] A) (x y : Quotient (cups2.circles cups2) → A) :
    mul Δ (single R A cups2 cups2 (tprod R x)) (single R A cups2 cups2 (tprod R y)) =
      single R A cups2 cups2 (tprod R (x * y)) := by
  have h32 : ∀ i j, Relation.EqvGen (fun i j => cups2.pair i = j ∨ cups2.pair i = j ∨
      cups2.pair i = j) i j → Relation.EqvGen (fun i j => cups2.pair i = j ∨ cups2.pair i = j)
      i j := fun i j h => h.mono fun _ _ h => h.elim .inl fun h => h.elim .inl .inr
  have h23 : ∀ i j, Relation.EqvGen (fun i j => cups2.pair i = j ∨ cups2.pair i = j) i j →
      Relation.EqvGen (fun i j => cups2.pair i = j ∨ cups2.pair i = j ∨ cups2.pair i = j) i j :=
    fun i j h => h.mono fun _ _ h => h.elim .inl fun h => .inr (.inl h)
  have hout : ∀ o : Quotient (cups2.circles cups2), outCircle cups2 cups2 cups2 o = o := by
    intro o
    unfold outCircle
    conv_rhs => rw [← Quotient.out_eq o]
    exact Quotient.sound (h32 _ _ (Quotient.mk_out (s := contractionComponents cups2 cups2 cups2)
      o.out))
  have hne : ∀ K : Quotient (contractionComponents cups2 cups2 cups2),
      1 ≤ Nat.card {x : Quotient (cups2.circles cups2) //
        Quotient.mk (contractionComponents cups2 cups2 cups2) x.out = K} := by
    intro K
    have : Nonempty {x : Quotient (cups2.circles cups2) //
        Quotient.mk (contractionComponents cups2 cups2 cups2) x.out = K} := by
      refine ⟨⟨Quotient.mk _ K.out, ?_⟩⟩
      conv_rhs => rw [← Quotient.out_eq K]
      exact Quotient.sound (h23 _ _ (Quotient.mk_out (s := cups2.circles cups2) K.out))
    exact Nat.card_pos
  have hg : ∀ K, genus cups2 cups2 cups2 cups2 K = 0 := by
    intro K
    have hv : Nat.card {i // Quotient.mk (contractionComponents cups2 cups2 cups2) i = K} ≤ 4 :=
      (Finite.card_subtype_le _).trans (by simp)
    have := hne K
    unfold genus
    omega
  have hC : contractionElement Δ cups2 cups2 cups2 cups2 = 1 := by
    rw [contractionElement]
    refine Finset.prod_eq_one fun o _ => ?_
    rw [if_pos (hout o), hg, pow_zero, map_one]
  have hprod : ∀ z : Quotient (cups2.circles cups2) → A,
      ∏ i, singleAlgHom (R := R) (A := fun _ => A) i (z i) = tprod R z := by
    intro z
    simp only [singleAlgHom_apply]
    calc ∏ i, tprod R (MonoidHom.mulSingle _ i (z i))
        = tprodMonoidHom R (∏ i, MonoidHom.mulSingle (fun _ => A) i (z i)) :=
          (map_prod
            (tprodMonoidHom R (A := fun _ : Quotient (cups2.circles cups2) => A)) _ _).symm
      _ = tprod R z := by
          simp only [MonoidHom.mulSingle_apply, Finset.univ_prod_mulSingle]; rfl
  rw [mul_single_single]
  congr 1
  simp only [mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, mergeAlong_tprod, hC, mul_one, hout, hprod, tprod_mul_tprod]

/-- Non-instance: a product of non-composable summands, `_c(Aⁿ)_b · _{b'}(Aⁿ)_a` with `b' ≠ b`,
is `0`. -/
theorem mul_single_single_of_ne {n : ℕ} (Δ : A →ₗ[R] A ⊗[R] A) (c b b' a : CrossinglessMatching n)
    (h : b' ≠ b) (x : Summand R A c b) (y : Summand R A b' a) :
    mul Δ (single R A c b x) (single R A b' a y) = 0 := by
  simp [mul, single, h]

/-- `Tr` vanishes on the off-diagonal summands `_b(Aⁿ)_a`, `b ≠ a`. -/
theorem trace_single_of_ne {n : ℕ} (ε : A →ₗ[R] R) {a b : CrossinglessMatching n} (h : b ≠ a)
    (x : Summand R A b a) : trace ε (single R A b a x) = 0 := by
  simp [trace, single, h]

/-- On the diagonal summand `_a(Aⁿ)_a = A^{⊗n}`, `Tr` is `ε^{⊗n}`: `Tr(⊗ᵢ xᵢ) = ∏ᵢ ε(xᵢ)` (not
`ε(∏ᵢ xᵢ)`). -/
theorem trace_single_tprod {n : ℕ} (ε : A →ₗ[R] R) (a : CrossinglessMatching n)
    (x : Quotient (a.circles a) → A) : trace ε (single R A a a (tprod R x)) = ∏ i, ε (x i) := by
  simp [trace, single]

/-- Degenerate case `n = 0`: on `A⁰ = R` the trace is the identity, `Tr(1) = 1` (the empty tensor
power of `ε`), whatever `ε(1)` is. -/
theorem trace_one_zero (ε : A →ₗ[R] R) : trace ε (one R A 0) = 1 := by
  rw [one, finsum_unique, PiTensorProduct.one_def, trace_single_tprod]
  simp

/-- Test (corrected): on Khovanov's `Hⁿ`, `n ≥ 1`, `Tr(1_a) = ε(1)ⁿ = 0`, since `ε(1) = 0`. -/
theorem arcRingTrace_single_one {n : ℕ} (hn : n ≠ 0) (a : CrossinglessMatching n) :
    Khovanov.arcRingTrace n (single ℤ (DualNumber ℤ) a a 1) = 0 := by
  rw [Khovanov.arcRingTrace, PiTensorProduct.one_def, trace_single_tprod]
  exact Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk _ ⟨0, by omega⟩))
    (show (1 : DualNumber ℤ).snd = 0 from TrivSqZeroExt.snd_one)

/-- On `Hⁿ`, `Tr(X ⊗ ⋯ ⊗ X) = ε(X)ⁿ = 1` on every diagonal summand. -/
theorem arcRingTrace_single_eps {n : ℕ} (a : CrossinglessMatching n) :
    Khovanov.arcRingTrace n (single ℤ (DualNumber ℤ) a a (⨂ₜ[ℤ] _, DualNumber.eps)) = 1 := by
  rw [Khovanov.arcRingTrace, trace_single_tprod]
  exact Finset.prod_eq_one fun _ _ => show (DualNumber.eps : DualNumber ℤ).snd = 1 from
    DualNumber.snd_eps

/-- `n = 1`: the pairing `_a(A¹)_a ⊗ _a(A¹)_a → R` is the Frobenius form `(x, y) ↦ ε(x y)` (not
`ε(x) ε(y)`). -/
theorem pairing_arc1 (Δ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R) (x y : A) :
    pairing Δ ε arc1 arc1 (⨂ₜ[R] _, x) (⨂ₜ[R] _, y) = ε (x * y) := by
  rw [pairing, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mul_arc1, trace_single_tprod,
    Fintype.prod_subsingleton _ q1]

/-- Degenerate case `n = 0`: on `A⁰ = R` the pairing is the multiplication of `R`. -/
theorem pairing_zero (Δ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R) (r s : R) :
    pairing Δ ε none0 none0 (r • 1) (s • 1) = r * s := by
  rw [pairing, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, (mul_zero_smul Δ r s).1,
    map_smul, map_smul, PiTensorProduct.one_def, trace_single_tprod]
  simp

end ArcAlgebra.Sanity
