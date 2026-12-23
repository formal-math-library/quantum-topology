import Canon.Topology.Knot.Khovanov.ArcAlgebra.Bimodule
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

noncomputable section

universe u

open CategoryTheory PiTensorProduct
open scoped TensorProduct DirectSum

namespace CobordismBimodule.Sanity

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]

/-- The element of `Cobₙ` joining the minus point `2n - 1 - k` to the plus point `k` (nested
arcs, the only element of `Cobₙ` that is also a crossingless matching for `n ≤ 1`). -/
def revCob (n : ℕ) : StdCobordism.BasicFromZero n :=
  ⟨{ arc := Equiv.sumCongr (Equiv.equivOfIsEmpty _ _)
      { toFun := fun y => ⟨Fin.rev y.1, by
          have := y.2; simp [OrientedZeroManifold.std, Fin.val_rev] at this ⊢; omega⟩
        invFun := fun x => ⟨Fin.rev x.1, by
          have := x.2; simp [OrientedZeroManifold.std, Fin.val_rev] at this ⊢; omega⟩
        left_inv := fun y => Subtype.ext (Fin.rev_rev _)
        right_inv := fun x => Subtype.ext (Fin.rev_rev _) }
     circles := 0 }, rfl⟩

theorem revCob_joins (n : ℕ) (i : Fin (2 * n)) (hi : n ≤ (i : ℕ)) :
    (revCob n).1.Joins i i.rev :=
  ⟨⟨i, by simp [OrientedZeroManifold.std]; omega⟩, rfl, rfl⟩

/-- The identity `(1, 1)`-cobordism `Vert`. -/
abbrev vert1 : StdCobordism 1 1 := OneCobordism.vert _

/-- `Vert` with one closed circle added. -/
def vertCircle : StdCobordism 1 1 := { arc := (OneCobordism.vert _).arc, circles := 1 }

/-- The four points of `W(c) Vert b` (`c = b` the arc of `Cob₁`) are joined: it is one circle. -/
lemma closure_vert_subsingleton : Subsingleton (Quotient
    (StdCobordism.closureSetoid (revCob 1) (revCob 1) vert1 (revCob 1) (revCob 1))) := by
  let s := StdCobordism.closureSetoid (revCob 1) (revCob 1) vert1 (revCob 1) (revCob 1)
  have j : (revCob 1).1.Joins 1 0 := revCob_joins 1 1 le_rfl
  have top : s.r (.inl 1) (.inl 0) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨1, 0, rfl, rfl, Or.inl j⟩)
  have bot : s.r (.inr 1) (.inr 0) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨1, 0, rfl, rfl, Or.inl j⟩))
  have vt : s.r (.inr 0) (.inl 0) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨.inl ⟨(0 : Fin 2), rfl⟩, rfl, rfl⟩))
  have h : ∀ z, s.r (.inl 0) z := by
    rintro (i | i) <;> fin_cases i
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _ top
    · exact Relation.EqvGen.symm _ _ vt
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ vt)
        (Relation.EqvGen.symm _ _ bot)
  exact ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h x)) (h y))⟩

/-- `W(c) Vert b` for `c = b` the arc of `Cob₁` is one circle, so `_cF_A(Vert)_b = A`.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem card_closure_vert : Nat.card (Quotient
    (StdCobordism.closureSetoid (revCob 1) (revCob 1) vert1 (revCob 1) (revCob 1))) = 1 := by
  have := closure_vert_subsingleton
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨Quotient.mk _ (.inl 0)⟩⟩

/-- For every `R` and `A`, the summand `_cF_A(Vert ⊔ O)_b` (`c = b` the arc of `Cob₁`) is
`A ⊗ A`, one factor for the circle of `W(c) Vert b` and one for the closed circle.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem summand_vertCircle : Nonempty
    (CobordismBimodule.Summand R A vertCircle (revCob 1) (revCob 1) ≃ₗ[R] ⨂[R] _ : Fin 2, A) := by
  have h : Nat.card (Quotient (StdCobordism.closureSetoid (revCob 1) (revCob 1) vertCircle
      (revCob 1) (revCob 1)) ⊕ Fin 1) = 2 := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin 1), Fintype.card_fin]
    exact congrArg (· + 1) card_closure_vert
  exact ⟨PiTensorProduct.reindex (R := R) (s := fun _ => A)
    ((Finite.equivFin _).trans (finCongr h))⟩

/-- `Cob₀` has one element, the empty cobordism. -/
instance basicFromZero_zero_unique : Unique (StdCobordism.BasicFromZero 0) where
  default := revCob 0
  uniq b := Subtype.ext (OneCobordism.ext (Equiv.ext fun t => by
      rcases t with x | x <;> exact absurd x.1.2 (by omega))
    (b.2.trans (revCob 0).2.symm))

/-- Degenerate: `F_A` of a `(0, 0)`-cobordism with `k` circles is `A^{⊗k}` (`Cob₀` is
the empty cobordism and `W(∅) a ∅` has no arc-circles).
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem cobordismBimodule_zero_zero (a : StdCobordism 0 0) :
    Nonempty (CobordismBimodule R A a ≃ₗ[R] ⨂[R] _ : Fin a.circles, A) := by
  classical
  let s := StdCobordism.closureSetoid (revCob 0) (revCob 0) a (revCob 0) (revCob 0)
  have : IsEmpty (Quotient s) := ⟨fun q => Quotient.inductionOn q fun x => by
    rcases x with i | i <;> exact absurd i.2 (by omega)⟩
  let p₀ : StdCobordism.BasicFromZero 0 × StdCobordism.BasicFromZero 0 := (default, default)
  let e₁ : CobordismBimodule R A a ≃ₗ[R] CobordismBimodule.Summand R A a default default :=
    { toFun := fun x => DirectSum.component R _ _ p₀ x
      invFun := fun v => DirectSum.lof R _
        (fun p : StdCobordism.BasicFromZero 0 × StdCobordism.BasicFromZero 0 =>
          CobordismBimodule.Summand R A a p.1 p.2) p₀ v
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => DFinsupp.ext fun p => by
        obtain rfl : p = p₀ := Prod.ext (Unique.eq_default _) (Unique.eq_default _)
        exact DirectSum.component.lof_self R _ _
      right_inv := fun v => DirectSum.component.lof_self
        (M := fun p : StdCobordism.BasicFromZero 0 × StdCobordism.BasicFromZero 0 =>
          CobordismBimodule.Summand R A a p.1 p.2) R p₀ v }
  exact ⟨e₁.trans (PiTensorProduct.reindex R (fun _ => A) (Equiv.emptySum _ _))⟩

theorem mergeAlong_of_isEmpty {ι κ : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq κ] (f : ι → κ)
    (v : ⨂[R] _ : ι, A) :
    ArcAlgebra.mergeAlong R A f v = PiTensorProduct.isEmptyEquiv ι v • 1 := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp [ArcAlgebra.mergeAlong, PiTensorProduct.isEmptyEquiv_apply_tprod]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]

/-- For every `Δ`, `A₀ ≅ R` as `R`-algebras (`Cob₀` is the empty cobordism and
`W(∅)∅` has no circles, so `A₀ = A^{⊗0} = R`), carrying `one` to `1` and `mul Δ` to the product
of `R`.
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
theorem cobordismAlgebra_zero (Δ : A →ₗ[R] A ⊗[R] A) :
    ∃ e : CobordismAlgebra R A 0 ≃ₗ[R] R, e (CobordismAlgebra.one R A 0) = 1 ∧
      ∀ x y, e (CobordismAlgebra.mul Δ x y) = e x * e y := by
  classical
  let d : StdCobordism.BasicFromZero 0 := default
  have : IsEmpty (Quotient (CobordismAlgebra.circles d d)) := ⟨fun q => Quotient.inductionOn q
    fun i => absurd i.2 (by omega)⟩
  let p₀ : StdCobordism.BasicFromZero 0 × StdCobordism.BasicFromZero 0 := (d, d)
  let e₁ : CobordismAlgebra R A 0 ≃ₗ[R] CobordismAlgebra.Summand R A d d :=
    { toFun := fun x => DirectSum.component R _ _ p₀ x
      invFun := fun v => CobordismAlgebra.single R A d d v
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => DFinsupp.ext fun p => by
        obtain rfl : p = p₀ := Prod.ext (Unique.eq_default _) (Unique.eq_default _)
        exact DirectSum.component.lof_self R _ _
      right_inv := fun v => DirectSum.component.lof_self
        (M := fun p : StdCobordism.BasicFromZero 0 × StdCobordism.BasicFromZero 0 =>
          CobordismAlgebra.Summand R A p.1 p.2) R p₀ v }
  refine ⟨e₁.trans (PiTensorProduct.isEmptyEquiv _), ?_, fun x y => ?_⟩
  · have h1 : CobordismAlgebra.one R A 0 = CobordismAlgebra.single R A d d 1 := by
      rw [CobordismAlgebra.one, finsum_unique]
    rw [LinearEquiv.trans_apply, h1, show e₁ (CobordismAlgebra.single R A d d 1) = 1 from
      e₁.apply_symm_apply 1, PiTensorProduct.one_def, PiTensorProduct.isEmptyEquiv_apply_tprod]
  · obtain ⟨u, rfl⟩ := e₁.symm.surjective x
    obtain ⟨v, rfl⟩ := e₁.symm.surjective y
    have hm : CobordismAlgebra.mul Δ (e₁.symm u) (e₁.symm v) =
        e₁.symm (CobordismAlgebra.mulSummand Δ d d d d u v) := by
      simp [e₁, CobordismAlgebra.mul, CobordismAlgebra.single]
    simp only [hm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [CobordismAlgebra.mulSummand, CobordismBimodule.surfaceMap]
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mulRight_apply,
      mergeAlong_of_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, mul_one, map_smul,
      smul_eq_mul]
    simp only [LinearMap.smul_apply, LinearMap.mul_apply', mul_one, map_smul, smul_eq_mul]
    rw [PiTensorProduct.one_def, PiTensorProduct.isEmptyEquiv_apply_tprod, mul_one, mul_comm]

/-- Khovanov's `A = ℤ[X]/(X²)`; a component merging two circles into one along three
saddles (genus `(2 + 3 - 3)/2 = 1`) multiplies by the handle element `m(Δ 1) = 2X`.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem khovanov_surfaceMap_handle :
    CobordismBimodule.surfaceMap (Khovanov.comul ℤ) (ι₁ := Unit) (ι₂ := Unit) (κ := Unit)
      (Γ := Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ => 3)
      (tprod ℤ fun _ => (1 : DualNumber ℤ)) (tprod ℤ fun _ => (1 : DualNumber ℤ)) =
      tprod ℤ fun _ => (2 * DualNumber.eps : DualNumber ℤ) := by
  simp [CobordismBimodule.surfaceMap, ArcAlgebra.mergeAlong, Khovanov.comul]
  congr 1
  funext u
  simp [two_mul]

/-- Khovanov's `A = ℤ[X]/(X²)`; a pair of pants splitting one circle into two (one
saddle, genus `0`) sends `1` to `Δ(1) = 1 ⊗ X + X ⊗ 1`.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem khovanov_surfaceMap_split :
    CobordismBimodule.surfaceMap (Khovanov.comul ℤ) (ι₁ := Unit) (ι₂ := Empty) (κ := Bool)
      (Γ := Unit) (fun _ => ()) Empty.elim (fun _ => ()) (fun _ => false) (fun _ => 1)
      (tprod ℤ fun _ => (1 : DualNumber ℤ)) (tprod ℤ Empty.elim) =
      PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Bool => DualNumber ℤ) false
          DualNumber.eps +
        PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Bool => DualNumber ℤ) true
          DualNumber.eps := by
  simp [CobordismBimodule.surfaceMap, ArcAlgebra.mergeAlong, Khovanov.comul]
  rw [← PiTensorProduct.one_def, one_mul, mul_one, add_comm]
  convert rfl

open scoped Classical in
/-- Non-instance: `x ∈ _d(Aₘ)_c` acts by `0` on `_{c'}F_A(a)_b` when `c' ≠ c` (also for `d = c'`).
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem actLeft_single_of_ne {m n : ℕ} (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism m n)
    (d c c' : StdCobordism.BasicFromZero m) (b : StdCobordism.BasicFromZero n) (h : c' ≠ c)
    (x : CobordismAlgebra.Summand R A d c) (v : CobordismBimodule.Summand R A a c' b) :
    actLeft Δ a (CobordismAlgebra.single R A d c x) (DirectSum.lof R _
      (fun p : StdCobordism.BasicFromZero m × StdCobordism.BasicFromZero n =>
        CobordismBimodule.Summand R A a p.1 p.2) (c', b) v) = 0 := by
  simp [actLeft, CobordismAlgebra.single, h]

open scoped Classical in
/-- Non-instance: `y ∈ _{c'}(Aₙ)_b` acts by `0` on `_dF_A(a)_c` when `c' ≠ c`.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem actRight_single_of_ne {m n : ℕ} (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism m n)
    (d : StdCobordism.BasicFromZero m) (c c' b : StdCobordism.BasicFromZero n) (h : c' ≠ c)
    (v : CobordismBimodule.Summand R A a d c) (y : CobordismAlgebra.Summand R A c' b) :
    actRight Δ a (DirectSum.lof R _
      (fun p : StdCobordism.BasicFromZero m × StdCobordism.BasicFromZero n =>
        CobordismBimodule.Summand R A a p.1 p.2) (d, c) v)
      (CobordismAlgebra.single R A c' b y) = 0 := by
  simp [actRight, CobordismAlgebra.single, h]

open OneCobordism Set in
/-- Agreement: `Cobₙ` as `BasicFromZero n` (no closed circles) is the library's `cob n 0` (every
component meets the boundary, `IsBasic`).
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem basicFromZero_iff_mem_cob (n : ℕ) (b : StdCobordism n 0) :
    b.circles = 0 ↔ b ∈ StdCobordism.cob n 0 := by
  constructor
  · intro h p
    rcases p with ⟨t, s⟩ | ⟨k, _⟩
    · refine ⟨.inl ⟨t, 0⟩, ?_, ?_⟩
      · have hc : Continuous (fun r : unitInterval => (Sum.inl ⟨t, r⟩ : b.space)) :=
          continuous_inl.comp (continuous_sigmaMk (σ := fun _ => unitInterval))
        exact (isPreconnected_univ.image _ hc.continuousOn).subset_connectedComponent
          (x := Sum.inl ⟨t, s⟩) ⟨s, trivial, rfl⟩ ⟨0, trivial, rfl⟩
      · rcases t with ⟨x, hx⟩ | ⟨y, hy⟩
        · exact ⟨.inl x, by simp [OneCobordism.boundary, hx]⟩
        · exact ⟨.inr y, by simp [OneCobordism.boundary, hy]⟩
    · exact absurd k.2 (by omega)
  · intro h
    by_contra hne
    obtain ⟨q, hq, ⟨x, rfl⟩⟩ := h (.inr ⟨⟨0, by omega⟩, 0⟩)
    have hc : IsClopen (Set.range
        (Sum.inr : (Σ _ : Fin b.circles, AddCircle (1 : ℝ)) → b.space)) :=
      isClopen_range_inr
    obtain ⟨y, hy⟩ := (hc.connectedComponent_subset
      (x := (.inr ⟨⟨0, by omega⟩, 0⟩)) ⟨_, rfl⟩) hq
    rcases x with x | x <;> simp only [OneCobordism.boundary] at hy <;> split_ifs at hy

/-- `mergeAlong` along a map that is the identity is the identity. -/
theorem mergeAlong_of_eq_id {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : ∀ i, f i = i) (v : ⨂[R] _ : ι, A) : ArcAlgebra.mergeAlong R A f v = v := by
  obtain rfl : f = id := funext hf
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul]
    congr 1
    simp only [ArcAlgebra.mergeAlong, lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply, singleAlgHom_apply, id]
    rw [← tprod_prod]
    congr 1
    exact Finset.univ_prod_mulSingle x
  | add x y hx hy => rw [map_add, hx, hy]

/-- `mergeAlong` sends `1` to `1`. -/
theorem mergeAlong_one {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) :
    ArcAlgebra.mergeAlong R A f 1 = 1 := by
  rw [PiTensorProduct.one_def]
  simp only [ArcAlgebra.mergeAlong, lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply, Pi.one_apply, map_one,
    Finset.prod_const_one]

lemma one_le_card {α : Type*} [Finite α] (x : α) : 1 ≤ Nat.card α :=
  haveI : Nonempty α := ⟨x⟩
  Nat.card_pos

open scoped Classical in
/-- A surface whose inputs `ι₁ ⊔ κ` and outputs `κ` give one base output circle per component,
the second input circles mapping to their own output circle, with at most one saddle per component
(genus `0`), sends `1 ⊗ v` to `v`. -/
theorem surfaceMap_one_left (Δ : A →ₗ[R] A ⊗[R] A) {ι κ Γ : Type*} [Fintype ι] [Fintype κ]
    (in₁ : ι → Γ) (in₂ : κ → Γ) (out : κ → Γ) (base : Γ → κ) (s : Γ → ℕ)
    (h₂ : ∀ k, base (in₂ k) = k) (hb : ∀ k, base (out k) = k) (ho : ∀ k, in₂ k = out k)
    (hs : ∀ k, s (out k) ≤ 1) (v : ⨂[R] _ : κ, A) :
    surfaceMap Δ in₁ in₂ out base s 1 v = v := by
  have hprod : (∏ o, if base (out o) = o then
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) o
        (LinearMap.mul' R A (Δ 1) ^ ((2 + s (out o) - (Nat.card {i // in₁ i = out o} +
          Nat.card {i // in₂ i = out o} + Nat.card {k // out k = out o})) / 2))
      else Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (base (out o)))
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) o) (Δ 1)) = 1 := by
    refine Finset.prod_eq_one fun o _ => ?_
    have h₂ := one_le_card (⟨o, ho o⟩ : {i // in₂ i = out o})
    have h₃ := one_le_card (⟨o, rfl⟩ : {k // out k = out o})
    rw [if_pos (hb o), Nat.div_eq_of_lt (by have := hs o; omega), pow_zero, map_one]
  rw [surfaceMap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mulRight_apply,
    hprod, mul_one]
  rw [LinearMap.mul_apply', mergeAlong_of_eq_id (base ∘ in₂) h₂, mergeAlong_one, one_mul]

open scoped Classical in
/-- The mirror of `surfaceMap_one_left`: `v ⊗ 1 ↦ v`. -/
theorem surfaceMap_one_right (Δ : A →ₗ[R] A ⊗[R] A) {ι κ Γ : Type*} [Fintype ι] [Fintype κ]
    (in₁ : κ → Γ) (in₂ : ι → Γ) (out : κ → Γ) (base : Γ → κ) (s : Γ → ℕ)
    (h₁ : ∀ k, base (in₁ k) = k) (hb : ∀ k, base (out k) = k) (ho : ∀ k, in₁ k = out k)
    (hs : ∀ k, s (out k) ≤ 1) (v : ⨂[R] _ : κ, A) :
    surfaceMap Δ in₁ in₂ out base s v 1 = v := by
  have hprod : (∏ o, if base (out o) = o then
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) o
        (LinearMap.mul' R A (Δ 1) ^ ((2 + s (out o) - (Nat.card {i // in₁ i = out o} +
          Nat.card {i // in₂ i = out o} + Nat.card {k // out k = out o})) / 2))
      else Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (base (out o)))
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) o) (Δ 1)) = 1 := by
    refine Finset.prod_eq_one fun o _ => ?_
    have h₁ := one_le_card (⟨o, ho o⟩ : {i // in₁ i = out o})
    have h₃ := one_le_card (⟨o, rfl⟩ : {k // out k = out o})
    rw [if_pos (hb o), Nat.div_eq_of_lt (by have := hs o; omega), pow_zero, map_one]
  rw [surfaceMap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mulRight_apply,
    hprod, mul_one]
  rw [LinearMap.mul_apply', mergeAlong_of_eq_id (base ∘ in₁) h₁, mergeAlong_one, mul_one]

lemma isEmpty_closure_zero (a : StdCobordism 0 0) (t t' : StdCobordism.BasicFromZero 0)
    (b b' : StdCobordism.BasicFromZero 0) :
    IsEmpty (Quotient (StdCobordism.closureSetoid t t' a b b')) :=
  ⟨fun q => Quotient.inductionOn q fun x => by rcases x with i | i <;> exact absurd i.2 (by omega)⟩

open scoped Classical in
theorem leftSummand_zero_zero (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism 0 0)
    (d : StdCobordism.BasicFromZero 0) (v : CobordismBimodule.Summand R A a d d) :
    leftSummand Δ a d d d d 1 v = v := by
  have := isEmpty_closure_zero a d d d d
  rw [leftSummand]
  apply surfaceMap_one_left
  · rintro (q | k)
    · exact isEmptyElim q
    · rfl
  · rintro (q | k)
    · exact isEmptyElim q
    · rfl
  · intro _; rfl
  · rintro (q | k)
    · exact isEmptyElim q
    · simp

open scoped Classical in
theorem rightSummand_zero_zero (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism 0 0)
    (d : StdCobordism.BasicFromZero 0) (v : CobordismBimodule.Summand R A a d d) :
    rightSummand Δ a d d d d v 1 = v := by
  have := isEmpty_closure_zero a d d d d
  rw [rightSummand]
  apply surfaceMap_one_right
  · rintro (q | k)
    · exact isEmptyElim q
    · rfl
  · rintro (q | k)
    · exact isEmptyElim q
    · rfl
  · intro _; rfl
  · rintro (q | k)
    · exact isEmptyElim q
    · simp

/-- Degenerate (characterisation 4, action half): for every `Δ` and every
`(0, 0)`-cobordism `a`, the unit of `A₀ = R` acts on `F_A(a)` as the identity on the left.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem actLeft_one_zero (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism 0 0)
    (v : CobordismBimodule R A a) : actLeft Δ a (CobordismAlgebra.one R A 0) v = v := by
  classical
  have h1 : CobordismAlgebra.one R A 0 = CobordismAlgebra.single R A default default 1 := by
    rw [CobordismAlgebra.one, finsum_unique]
  rw [h1]
  induction v using DirectSum.induction_on with
  | zero => exact map_zero _
  | of p x =>
    obtain ⟨p₁, p₂⟩ := p
    obtain rfl := Subsingleton.elim p₁ default
    obtain rfl := Subsingleton.elim p₂ default
    rw [← DirectSum.lof_eq_of R]
    simp [actLeft, CobordismAlgebra.single, leftSummand_zero_zero]
  | add x y hx hy => rw [map_add, hx, hy]

/-- Degenerate (characterisation 4, action half): for every `Δ` and every
`(0, 0)`-cobordism `a`, the unit of `A₀ = R` acts on `F_A(a)` as the identity on the right.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem actRight_one_zero (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism 0 0)
    (v : CobordismBimodule R A a) : actRight Δ a v (CobordismAlgebra.one R A 0) = v := by
  classical
  have h1 : CobordismAlgebra.one R A 0 = CobordismAlgebra.single R A default default 1 := by
    rw [CobordismAlgebra.one, finsum_unique]
  rw [h1]
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | of p x =>
    obtain ⟨p₁, p₂⟩ := p
    obtain rfl := Subsingleton.elim p₁ default
    obtain rfl := Subsingleton.elim p₂ default
    rw [← DirectSum.lof_eq_of R]
    simp [actRight, CobordismAlgebra.single, rightSummand_zero_zero]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]

lemma card_half_le_one (P : Fin (2 * 1) → Prop) : Nat.card {i // P i} / 2 ≤ 1 := by
  have := Finite.card_subtype_le P
  rw [Nat.card_eq_fintype_card (α := Fin (2 * 1)), Fintype.card_fin] at this
  omega

open scoped Classical in
/-- For every `Δ`, `1_c ⊗ _cF_A(Vert₁)_c ↦ _cF_A(Vert₁)_c` is the identity
(`c = revCob 1`; the surface `Id_{W(c)} S(c) Id_{Vert c}` is a pair of pants with one saddle).
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem leftSummand_vert1 (Δ : A →ₗ[R] A ⊗[R] A)
    (v : CobordismBimodule.Summand R A vert1 (revCob 1) (revCob 1)) :
    leftSummand Δ vert1 (revCob 1) (revCob 1) (revCob 1) (revCob 1) 1 v = v := by
  have := closure_vert_subsingleton
  rw [leftSummand]
  apply surfaceMap_one_left
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · intro _; rfl
  · rintro (q | k)
    · exact card_half_le_one _
    · exact k.elim0

open scoped Classical in
/-- For every `Δ`, `_cF_A(Vert₁)_c ⊗ 1_c ↦ _cF_A(Vert₁)_c` is the identity
(`c = revCob 1`; the surface `Id_{W(c) Vert} S(c) Id_c` is a pair of pants with one saddle).
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem rightSummand_vert1 (Δ : A →ₗ[R] A ⊗[R] A)
    (v : CobordismBimodule.Summand R A vert1 (revCob 1) (revCob 1)) :
    rightSummand Δ vert1 (revCob 1) (revCob 1) (revCob 1) (revCob 1) v 1 = v := by
  have := closure_vert_subsingleton
  rw [rightSummand]
  apply surfaceMap_one_right
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · intro _; rfl
  · rintro (q | k)
    · exact card_half_le_one _
    · exact k.elim0

/-- A `(1, 3)`-cobordism `a₃` with no circles: its arcs go from the bottom points `0, 1, 2` to
`4, 3` and the top point `0`, and from the top point `1` to the bottom point `5`. With `c` the arc
of `Cob₁` and `b = revCob 3`, `W(c) a₃ b` is one circle through all eight points. -/
def capThree : StdCobordism 1 3 where
  arc :=
    { toFun := fun
        | .inl x => if (show Fin (2 * 3) from x.1).val = 0 then .inl ⟨(4 : Fin (2 * 3)), by decide⟩
            else if (show Fin (2 * 3) from x.1).val = 1 then .inl ⟨(3 : Fin (2 * 3)), by decide⟩
            else .inr ⟨(0 : Fin (2 * 1)), by decide⟩
        | .inr _ => .inl ⟨(5 : Fin (2 * 3)), by decide⟩
      invFun := fun
        | .inl x => if (show Fin (2 * 3) from x.1).val = 3 then .inl ⟨(1 : Fin (2 * 3)), by decide⟩
            else if (show Fin (2 * 3) from x.1).val = 4 then .inl ⟨(0 : Fin (2 * 3)), by decide⟩
            else .inr ⟨(1 : Fin (2 * 1)), by decide⟩
        | .inr _ => .inl ⟨(2 : Fin (2 * 3)), by decide⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · change Fin (2 * 3) at x; fin_cases x <;> first | rfl | exact absurd hx (by decide)
        · change Fin (2 * 1) at y; fin_cases y <;> first | rfl | exact absurd hy (by decide)
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · change Fin (2 * 3) at x; fin_cases x <;> first | rfl | exact absurd hx (by decide)
        · change Fin (2 * 1) at y; fin_cases y <;> first | rfl | exact absurd hy (by decide) }
  circles := 0

/-- `W(c) a₃ b` (`c` the arc of `Cob₁`, `b = revCob 3`) is one circle. -/
lemma closure_capThree_subsingleton : Subsingleton (Quotient
    (StdCobordism.closureSetoid (revCob 1) (revCob 1) capThree (revCob 3) (revCob 3))) := by
  let s := StdCobordism.closureSetoid (revCob 1) (revCob 1) capThree (revCob 3) (revCob 3)
  have top : s.r (.inl 1) (.inl 0) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨1, 0, rfl, rfl, Or.inl (revCob_joins 1 1 le_rfl)⟩)
  have bot (i : Fin (2 * 3)) (hi : 3 ≤ (i : ℕ)) : s.r (.inr i) (.inr i.rev) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨i, i.rev, rfl, rfl, Or.inl (revCob_joins 3 i hi)⟩))
  have arc (t) : s.r (Sum.elim (fun p => .inr p.1) (fun q => .inl q.1) t)
      (Sum.elim (fun p => .inr p.1) (fun q => .inl q.1) (capThree.arc t)) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨t, rfl, rfl⟩))
  have a0 : s.r (.inr 0) (.inr 4) := arc (.inl ⟨(0 : Fin (2 * 3)), by decide⟩)
  have a1 : s.r (.inr 1) (.inr 3) := arc (.inl ⟨(1 : Fin (2 * 3)), by decide⟩)
  have a2 : s.r (.inr 2) (.inl 0) := arc (.inl ⟨(2 : Fin (2 * 3)), by decide⟩)
  have a3 : s.r (.inl 1) (.inr 5) := arc (.inr ⟨(1 : Fin (2 * 1)), by decide⟩)
  have b3 : s.r (.inr 3) (.inr 2) := bot 3 (by decide)
  have b4 : s.r (.inr 4) (.inr 1) := bot 4 (by decide)
  have b5 : s.r (.inr 5) (.inr 0) := bot 5 (by decide)
  have h2 : s.r (.inl 0) (.inr 2) := Relation.EqvGen.symm _ _ a2
  have h3 : s.r (.inl 0) (.inr 3) := Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ b3)
  have h1 : s.r (.inl 0) (.inr 1) := Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.symm _ _ a1)
  have h4 : s.r (.inl 0) (.inr 4) := Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ b4)
  have h0 : s.r (.inl 0) (.inr 0) := Relation.EqvGen.trans _ _ _ h4 (Relation.EqvGen.symm _ _ a0)
  have h5 : s.r (.inl 0) (.inr 5) := Relation.EqvGen.trans _ _ _ h0 (Relation.EqvGen.symm _ _ b5)
  have h : ∀ z, s.r (.inl 0) z := by
    rintro (i | i) <;> fin_cases i
    exacts [Relation.EqvGen.refl _, Relation.EqvGen.symm _ _ top, h0, h1, h2, h3, h4, h5]
  exact ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h x)) (h y))⟩

open scoped Classical in
/-- `1_c` acts as the identity on `_cF_A(a₃)_b` (`c` the arc of `Cob₁`, `b = revCob 3`), for
every `Δ`: one component, with the one saddle of `S(c)` (the two top points), genus `0`. -/
theorem leftSummand_capThree (Δ : A →ₗ[R] A ⊗[R] A)
    (v : CobordismBimodule.Summand R A capThree (revCob 1) (revCob 3)) :
    leftSummand Δ capThree (revCob 1) (revCob 1) (revCob 1) (revCob 3) 1 v = v := by
  have := closure_capThree_subsingleton
  rw [leftSummand]
  apply surfaceMap_one_left
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · intro _; rfl
  · rintro (q | k)
    · exact card_half_le_one _
    · exact k.elim0

open scoped Classical in
/-- Khovanov's `A = ℤ[X]/(X²)`; `1_c` acts on `_cF_A(a₃)_b = A` (`c` the arc of `Cob₁`,
`b = revCob 3`) as the identity. The saddles of the left action are those of `S(c)`, on the two
top points: counted on the six bottom points they would give genus `1` and the value `2X`.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem khovanov_leftSummand_capThree :
    leftSummand (Khovanov.comul ℤ) capThree (revCob 1) (revCob 1) (revCob 1) (revCob 3) 1 1 = 1 :=
  leftSummand_capThree _ 1

/-- `W(d) a₃ᶠ c` (`d = revCob 3`, `c` the arc of `Cob₁`, `a₃ᶠ = W(a₃)`) is one circle. -/
lemma closure_capThree_flip_subsingleton : Subsingleton (Quotient
    (StdCobordism.closureSetoid (revCob 3) (revCob 3) capThree.flip (revCob 1) (revCob 1))) := by
  let s := StdCobordism.closureSetoid (revCob 3) (revCob 3) capThree.flip (revCob 1) (revCob 1)
  have bot : s.r (.inr 1) (.inr 0) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨1, 0, rfl, rfl, Or.inl (revCob_joins 1 1 le_rfl)⟩))
  have top (i : Fin (2 * 3)) (hi : 3 ≤ (i : ℕ)) : s.r (.inl i) (.inl i.rev) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨i, i.rev, rfl, rfl, Or.inl (revCob_joins 3 i hi)⟩)
  have arc (t) : s.r (Sum.elim (fun p => .inr p.1) (fun q => .inl q.1) t)
      (Sum.elim (fun p => .inr p.1) (fun q => .inl q.1) (capThree.flip.arc t)) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨t, rfl, rfl⟩))
  have a0 : s.r (.inr 0) (.inl 2) := arc (.inl ⟨(0 : Fin (2 * 1)), by decide⟩)
  have a3 : s.r (.inl 3) (.inl 1) := arc (.inr ⟨(3 : Fin (2 * 3)), by decide⟩)
  have a4 : s.r (.inl 4) (.inl 0) := arc (.inr ⟨(4 : Fin (2 * 3)), by decide⟩)
  have a5 : s.r (.inl 5) (.inr 1) := arc (.inr ⟨(5 : Fin (2 * 3)), by decide⟩)
  have t3 : s.r (.inl 3) (.inl 2) := top 3 (by decide)
  have t4 : s.r (.inl 4) (.inl 1) := top 4 (by decide)
  have t5 : s.r (.inl 5) (.inl 0) := top 5 (by decide)
  have h2 : s.r (.inr 0) (.inl 2) := a0
  have h3 : s.r (.inr 0) (.inl 3) := Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ t3)
  have h1 : s.r (.inr 0) (.inl 1) := Relation.EqvGen.trans _ _ _ h3 a3
  have h4 : s.r (.inr 0) (.inl 4) := Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ t4)
  have h0 : s.r (.inr 0) (.inl 0) := Relation.EqvGen.trans _ _ _ h4 a4
  have h5 : s.r (.inr 0) (.inl 5) := Relation.EqvGen.trans _ _ _ h0 (Relation.EqvGen.symm _ _ t5)
  have h : ∀ z, s.r (.inr 0) z := by
    rintro (i | i) <;> fin_cases i
    exacts [h0, h1, h2, h3, h4, h5, Relation.EqvGen.refl _, Relation.EqvGen.symm _ _ bot]
  exact ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h x)) (h y))⟩

open scoped Classical in
/-- `1_c` acts as the identity on `_dF_A(a₃ᶠ)_c` on the right (`d = revCob 3`, `c` the arc of
`Cob₁`), for every `Δ`. -/
theorem rightSummand_capThree_flip (Δ : A →ₗ[R] A ⊗[R] A)
    (v : CobordismBimodule.Summand R A capThree.flip (revCob 3) (revCob 1)) :
    rightSummand Δ capThree.flip (revCob 3) (revCob 1) (revCob 1) (revCob 1) v 1 = v := by
  have := closure_capThree_flip_subsingleton
  rw [rightSummand]
  apply surfaceMap_one_right
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · rintro (q | k)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact k.elim0
  · intro _; rfl
  · rintro (q | k)
    · exact card_half_le_one _
    · exact k.elim0

open scoped Classical in
/-- Khovanov's `A = ℤ[X]/(X²)`; `1_c` acts on `_dF_A(a₃ᶠ)_c = A` (`d = revCob 3`, `c`
the arc of `Cob₁`) on the right as the identity. The saddles of the right action are those of
`S(c)`, on the two bottom points: counted on the six top points they would give genus `1`, `2X`.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
theorem khovanov_rightSummand_capThree_flip :
    rightSummand (Khovanov.comul ℤ) capThree.flip (revCob 3) (revCob 1) (revCob 1) (revCob 1) 1 1 =
      1 :=
  rightSummand_capThree_flip _ 1

section SweetAgreement

open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- Agreement: the ring structure of `toMon h n` multiplies by `mul Δ`, in this order (`Aₙ`, not
`Aₙᵒᵖ`).
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
theorem toMon_mul {Δ : A →ₗ[R] A ⊗[R] A} (h : CobordismAlgebra.IsAlgebra Δ) (n : ℕ)
    (x y : (CobordismAlgebra.toMon h n).X) : x * y = CobordismAlgebra.mul Δ x y :=
  rfl

/-- Agreement: the unit of the ring `toMon h n` is `one = Σ_a 1_a`.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
theorem toMon_one {Δ : A →ₗ[R] A ⊗[R] A} (h : CobordismAlgebra.IsAlgebra Δ) (n : ℕ) :
    (1 : (CobordismAlgebra.toMon h n).X) = CobordismAlgebra.one R A n :=
  one_smul R (CobordismAlgebra.one R A n)

/-- Agreement: on the regular bimodule `X` the left module structure is left multiplication.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
theorem regular_smul (X : Mon (ModuleCat.{u} R)) (x v : X.X) :
    letI := (Bimod.regular X).leftModule
    x • (show (Bimod.regular X).X from v) = x * v :=
  rfl

/-- Characterisation: a sweet bimodule is finitely generated as a right module, not only as a
left one.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
theorem isSweet_finite_right {X Y : Mon (ModuleCat.{u} R)} (M : Bimod X Y) (h : M.IsSweet) :
    letI := M.rightModule
    Module.Finite Y.Xᵐᵒᵖ M.X :=
  letI := M.leftModule
  letI := M.rightModule
  letI : SMulCommClass X.X Y.Xᵐᵒᵖ M.X := ⟨fun x y v =>
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.middle_assoc) (x ⊗ₜ v ⊗ₜ y.unop)).symm⟩
  IsSweetBimodule.finite_right h

attribute [local instance] Bimod.monBicategory in
/-- Characterisation: a 1-morphism `k → l` of `B_A` is a sweet `(A_l, A_k)`-bimodule, and the
composite `f ≫ g` is `F(g) ⊗_{A_l} F(f)` (Mathlib's `g ≫ f`), the source's direction.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
theorem oneCell_isSweet {Δ : A →ₗ[R] A ⊗[R] A} {h : CobordismAlgebra.IsAlgebra Δ}
    (hs : CobordismAlgebra.SweetClosed h) (k l j : CobordismAlgebra.SweetBimoduleBicategory hs)
    (f : k ⟶ l) (g : l ⟶ j) :
    Bimod.IsSweet (f.unop.1.hom :
      Bimod (CobordismAlgebra.toMon h l.unop.as) (CobordismAlgebra.toMon h k.unop.as)) ∧
    (f ≫ g).unop.1 = g.unop.1 ≫ f.unop.1 :=
  ⟨f.unop.2, rfl⟩

attribute [local instance] Bimod.monBicategory in
/-- Degenerate: the identity 1-cell of `n` in `B_A` is the regular bimodule `Aₙ`, and it is sweet.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
theorem id_oneCell_isSweet {Δ : A →ₗ[R] A ⊗[R] A} {h : CobordismAlgebra.IsAlgebra Δ}
    (hs : CobordismAlgebra.SweetClosed h) (k : CobordismAlgebra.SweetBimoduleBicategory hs) :
    ((𝟙 k : k ⟶ k).unop.1.hom : Bimod (CobordismAlgebra.toMon h k.unop.as)
      (CobordismAlgebra.toMon h k.unop.as)) = Bimod.regular (CobordismAlgebra.toMon h k.unop.as) ∧
    Bimod.IsSweet (Bimod.regular (CobordismAlgebra.toMon h k.unop.as)) :=
  ⟨rfl, (𝟙 k : k ⟶ k).unop.2⟩

end SweetAgreement

end CobordismBimodule.Sanity

namespace CobordismBimodule.Sanity

/-- The idempotents `e_false = (1, 0)`, `e_true = (0, 1)` of `ℚ × ℚ`. -/
def idem (b : Bool) : ℚ × ℚ := if b then (0, 1) else (1, 0)

/-- The coordinate projections `ℚ × ℚ → ℚ`, `proj b (e_c) = [b = c]`. -/
def proj (b : Bool) : ℚ × ℚ →ₐ[ℚ] ℚ := if b then AlgHom.snd ℚ ℚ ℚ else AlgHom.fst ℚ ℚ ℚ

/-- The comultiplication of `ℚ × ℚ` with counit `ε(x, y) = x + y`: `Δ(e_b) = e_b ⊗ e_b`. -/
def splitComul : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
  (TensorProduct.mk ℚ _ _).flip (idem false) ∘ₗ LinearMap.mulRight ℚ (idem false) +
    (TensorProduct.mk ℚ _ _).flip (idem true) ∘ₗ LinearMap.mulRight ℚ (idem true)

theorem splitComul_one :
    splitComul 1 = idem false ⊗ₜ idem false + idem true ⊗ₜ idem true := by
  simp [splitComul]

theorem proj_idem (b c : Bool) : proj c (idem b) = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [proj, idem]

theorem mul'_splitComul_one : LinearMap.mul' ℚ (ℚ × ℚ) (splitComul 1) = 1 := by
  rw [splitComul_one, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply]
  ext <;> simp [idem]

theorem eq_sum_idem (x : ℚ × ℚ) : x = ∑ b, proj b x • idem b := by
  ext <;> simp [proj, idem]

variable {ι : Type*} [Fintype ι]

/-- Evaluation of `(ℚ × ℚ)^{⊗ι}` at a colouring `σ : ι → Bool`, an algebra map to `ℚ`. -/
def ev (σ : ι → Bool) : (⨂[ℚ] _ : ι, ℚ × ℚ) →ₐ[ℚ] ℚ :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra ℚ ι ℚ).compLinearMap fun i => (proj (σ i)).toLinearMap)
    (by simp) (fun x y => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.mul_apply, AlgHom.toLinearMap_apply, map_mul, Finset.prod_mul_distrib])

theorem ev_tprod (σ : ι → Bool) (x : ι → ℚ × ℚ) :
    ev σ (PiTensorProduct.tprod ℚ x) = ∏ i, proj (σ i) (x i) := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod ℚ x) = _
  rw [PiTensorProduct.lift.tprod]
  simp

theorem ev_single [DecidableEq ι] (σ : ι → Bool) (i : ι) (a : ℚ × ℚ) :
    ev σ (PiTensorProduct.singleAlgHom (R := ℚ) (A := fun _ : ι => ℚ × ℚ) i a) =
      proj (σ i) a := by
  rw [PiTensorProduct.singleAlgHom_apply, ev_tprod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem ev_mergeAlong {κ : Type*} [Fintype κ] [DecidableEq κ] (f : ι → κ) (σ : κ → Bool)
    (x : ⨂[ℚ] _ : ι, ℚ × ℚ) :
    ev σ (ArcAlgebra.mergeAlong ℚ (ℚ × ℚ) f x) = ev (σ ∘ f) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [ArcAlgebra.mergeAlong, map_smul, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, map_prod, ev_single, ev_tprod, Function.comp_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

open scoped Classical in
theorem ev_tprod_idem (σ τ : ι → Bool) :
    ev σ (PiTensorProduct.tprod ℚ fun i => idem (τ i)) = if τ = σ then 1 else 0 := by
  rw [ev_tprod]
  simp only [proj_idem]
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => by simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

open scoped Classical in
theorem eq_sum_ev (v : ⨂[ℚ] _ : ι, ℚ × ℚ) :
    v = ∑ σ : ι → Bool, ev σ v • PiTensorProduct.tprod ℚ fun i => idem (σ i) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum, ev_tprod]
    congr 1
    conv_lhs => rw [show x = fun i => ∑ b, proj b (x i) • idem b from
      funext fun i => eq_sum_idem (x i)]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MultilinearMap.map_smul_univ]
  | add x y hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]

open scoped Classical in
theorem ev_surfaceMap {ι₁ ι₂ κ Γ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (in₁ : ι₁ → Γ) (in₂ : ι₂ → Γ) (out : κ → Γ) (base : Γ → κ) (s : Γ → ℕ) (σ : κ → Bool)
    (x : ⨂[ℚ] _ : ι₁, ℚ × ℚ) (y : ⨂[ℚ] _ : ι₂, ℚ × ℚ) :
    ev σ (CobordismBimodule.surfaceMap splitComul in₁ in₂ out base s x y) =
      ev (σ ∘ base ∘ in₁) x * ev (σ ∘ base ∘ in₂) y *
        ∏ o, if base (out o) = o ∨ σ (base (out o)) = σ o then 1 else 0 := by
  simp only [CobordismBimodule.surfaceMap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.mulRight_apply, map_mul, map_prod, ev_mergeAlong]
  congr 1
  refine Finset.prod_congr rfl fun o _ => ?_
  by_cases h : base (out o) = o
  · rw [if_pos h, if_pos (Or.inl h), ev_single, mul'_splitComul_one, one_pow, map_one]
  · rw [if_neg h, splitComul_one, map_add, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, map_add, map_mul, map_mul, ev_single,
      ev_single, ev_single, ev_single, proj_idem, proj_idem, proj_idem, proj_idem]
    simp only [h, false_or]
    cases σ (base (out o)) <;> cases σ o <;> simp

section Split

variable {n : ℕ}

instance basicFromZero_finite (n : ℕ) : Finite (StdCobordism.BasicFromZero n) :=
  Finite.of_injective (fun b => b.1.arc) fun b b' h =>
    Subtype.ext (OneCobordism.ext h (b.2.trans b'.2.symm))

open scoped Classical in
/-- `Cobₙ` as a `Fintype` (classical). -/
instance basicFromZero_fintype (n : ℕ) : Fintype (StdCobordism.BasicFromZero n) :=
  Fintype.ofFinite _

/-- The colouring `χ` of the points of `n` is constant on the arcs of `a`. -/
def Compat (χ : Fin (2 * n) → Bool) (a : StdCobordism.BasicFromZero n) : Prop :=
  ∀ i j, a.1.Joins i j → χ i = χ j

/-- The elements of `Cobₙ` whose arcs `χ` is constant on. -/
abbrev CobC (χ : Fin (2 * n) → Bool) : Type := {a : StdCobordism.BasicFromZero n // Compat χ a}

instance cobC_finite (χ : Fin (2 * n) → Bool) : Finite (CobC χ) := Subtype.finite

/-- `Cobₙ^χ` as a `Fintype` (classical). -/
noncomputable instance cobC_fintype (χ : Fin (2 * n) → Bool) : Fintype (CobC χ) :=
  Fintype.ofFinite _

/-- Decidable equality on `Cobₙ^χ` (classical). -/
noncomputable instance cobC_decidableEq (χ : Fin (2 * n) → Bool) : DecidableEq (CobC χ) :=
  Classical.decEq _

variable (n) in
/-- The target `Π_χ Mat_{Cobₙ^χ}(ℚ)`. -/
abbrev Blocks : Type := (χ : Fin (2 * n) → Bool) → Matrix (CobC χ) (CobC χ) ℚ

/-- The colouring of the classes of `s` read off `χ` at representatives. -/
def col (χ : Fin (2 * n) → Bool) (s : Setoid (Fin (2 * n))) (q : Quotient s) : Bool := χ q.out

theorem const_of_eqvGen {r : Fin (2 * n) → Fin (2 * n) → Prop} {χ : Fin (2 * n) → Bool}
    (h : ∀ i j, r i j → χ i = χ j) {i j : Fin (2 * n)} (hij : Relation.EqvGen r i j) :
    χ i = χ j := by
  induction hij with
  | rel _ _ h' => exact h _ _ h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem col_mk {χ : Fin (2 * n) → Bool} {s : Setoid (Fin (2 * n))}
    (h : ∀ i j, s.r i j → χ i = χ j) (i : Fin (2 * n)) : col χ s (Quotient.mk s i) = χ i :=
  h _ _ (Quotient.mk_out (s := s) i)

theorem circles_const {χ : Fin (2 * n) → Bool} {b a : StdCobordism.BasicFromZero n}
    (hb : Compat χ b) (ha : Compat χ a) (i j : Fin (2 * n))
    (h : (CobordismAlgebra.circles b a).r i j) : χ i = χ j :=
  const_of_eqvGen (fun i j h => h.elim (ha i j) (hb i j)) h

open scoped Classical in
/-- `Φ` on the summand `_b(Aₙ)_a`: `v ↦ Σ_χ ev_χ(v) E^χ_{ba}`. -/
def phiSummand (b a : StdCobordism.BasicFromZero n) :
    CobordismAlgebra.Summand ℚ (ℚ × ℚ) b a →ₗ[ℚ] Blocks n :=
  LinearMap.pi fun χ => if h : Compat χ b ∧ Compat χ a then
    (ev (col χ (CobordismAlgebra.circles b a))).toLinearMap.smulRight
      (Matrix.single ⟨b, h.1⟩ ⟨a, h.2⟩ 1) else 0

open scoped Classical in
/-- `Φ : Aₙ → Π_χ Mat_{Cobₙ^χ}(ℚ)`. -/
def phi : CobordismAlgebra ℚ (ℚ × ℚ) n →ₗ[ℚ] Blocks n :=
  DirectSum.toModule ℚ _ _ fun p => phiSummand p.1 p.2

open scoped Classical in
theorem phi_single (b a : StdCobordism.BasicFromZero n)
    (v : CobordismAlgebra.Summand ℚ (ℚ × ℚ) b a) :
    phi (CobordismAlgebra.single ℚ (ℚ × ℚ) b a v) = phiSummand b a v := by
  simp [phi, CobordismAlgebra.single]

open scoped Classical in
theorem ev_mulSummand (c b a : StdCobordism.BasicFromZero n) (χ : Fin (2 * n) → Bool)
    (hc : Compat χ c) (ha : Compat χ a) (x : CobordismAlgebra.Summand ℚ (ℚ × ℚ) c b)
    (y : CobordismAlgebra.Summand ℚ (ℚ × ℚ) b a) :
    ev (col χ (CobordismAlgebra.circles c a))
        (CobordismAlgebra.mulSummand splitComul c b b a x y) =
      if Compat χ b then ev (col χ (CobordismAlgebra.circles c b)) x *
        ev (col χ (CobordismAlgebra.circles b a)) y else 0 := by
  set K := CobordismAlgebra.components c b a
  have hca := circles_const hc ha
  have sub : ∀ (b' a' : StdCobordism.BasicFromZero n) (hb' : b' = c ∨ b' = b)
      (ha' : a' = b ∨ a' = a) (i j : Fin (2 * n)),
      (CobordismAlgebra.circles b' a').r i j → K.r i j := by
    intro b' a' hb' ha' i j h
    refine Relation.EqvGen.mono (r := fun i j => a'.1.Joins i j ∨ b'.1.Joins i j)
      (fun i j h => ?_) _ _ h
    rcases h with h | h
    · rcases ha' with rfl | rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases hb' with rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  rw [CobordismAlgebra.mulSummand, ev_surfaceMap]
  split_ifs with hb
  · have hK : ∀ i j, K.r i j → χ i = χ j := fun i j h =>
      const_of_eqvGen (fun i j h => h.elim (ha i j) fun h => h.elim (hb i j) (hc i j)) h
    have base_col : ∀ z : Fin (2 * n), col χ (CobordismAlgebra.circles c a)
        (Quotient.mk _ (Quotient.mk K z).out) = χ z := fun z => by
      rw [col_mk hca]
      exact hK _ _ (Quotient.mk_out (s := K) z)
    rw [Finset.prod_eq_one, mul_one]
    · exact congrArg₂ (· * ·) (congrArg (fun σ => ev σ x) (funext fun q => base_col _))
        (congrArg (fun σ => ev σ y) (funext fun q => base_col _))
    · exact fun o _ => if_pos (Or.inr (base_col _))
  · simp only [Compat, not_forall] at hb
    obtain ⟨i, j, hij, hne⟩ := hb
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero_iff.mpr ?_)
    have hcol : ∀ z, col χ (CobordismAlgebra.circles c a) (Quotient.mk _ z) = χ z :=
      col_mk hca
    have hout : ∀ z, Quotient.mk K (Quotient.mk (CobordismAlgebra.circles c a) z).out =
        Quotient.mk K z := fun z =>
      Quotient.sound (sub c a (Or.inl rfl) (Or.inr rfl) _ _
        (Quotient.mk_out (s := CobordismAlgebra.circles c a) z))
    have hK : Quotient.mk K i = Quotient.mk K j :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inl hij)))
    have key : ∀ z, Quotient.mk K z = Quotient.mk K i →
        (Quotient.mk (CobordismAlgebra.circles c a)
            (Quotient.mk K (Quotient.mk (CobordismAlgebra.circles c a) z).out).out =
          Quotient.mk _ z ∨
        col χ (CobordismAlgebra.circles c a) (Quotient.mk _
            (Quotient.mk K (Quotient.mk (CobordismAlgebra.circles c a) z).out).out) =
          col χ (CobordismAlgebra.circles c a) (Quotient.mk _ z)) →
        χ (Quotient.mk K i).out = χ z := by
      intro z hz h
      rw [hout, hz] at h
      rcases h with h | h
      · have := congrArg (col χ (CobordismAlgebra.circles c a)) h
        rwa [hcol, hcol] at this
      · rwa [hcol, hcol] at h
    by_cases hβ : χ (Quotient.mk K i).out = χ i
    · exact ⟨Quotient.mk _ j, Finset.mem_univ _,
        if_neg fun h => hne (hβ.symm.trans (key j hK.symm h))⟩
    · exact ⟨Quotient.mk _ i, Finset.mem_univ _, if_neg fun h => hβ (key i rfl h)⟩

open scoped Classical in
theorem phi_mul_single (c b b' a : StdCobordism.BasicFromZero n)
    (x : CobordismAlgebra.Summand ℚ (ℚ × ℚ) c b) (y : CobordismAlgebra.Summand ℚ (ℚ × ℚ) b' a) :
    phi (CobordismAlgebra.mul splitComul (CobordismAlgebra.single ℚ (ℚ × ℚ) c b x)
      (CobordismAlgebra.single ℚ (ℚ × ℚ) b' a y)) =
      phi (CobordismAlgebra.single ℚ (ℚ × ℚ) c b x) *
        phi (CobordismAlgebra.single ℚ (ℚ × ℚ) b' a y) := by
  have hm : CobordismAlgebra.mul splitComul (CobordismAlgebra.single ℚ (ℚ × ℚ) c b x)
      (CobordismAlgebra.single ℚ (ℚ × ℚ) b' a y) = if b' = b then
        CobordismAlgebra.single ℚ (ℚ × ℚ) c a
          (CobordismAlgebra.mulSummand splitComul c b b' a x y) else 0 := by
    by_cases h : b' = b
    · subst h; simp [CobordismAlgebra.mul, CobordismAlgebra.single]
    · simp [CobordismAlgebra.mul, CobordismAlgebra.single, h]
  rw [hm, phi_single, phi_single]
  funext χ
  simp only [Pi.mul_apply]
  by_cases h : b' = b
  · subst h
    rw [if_pos rfl, phi_single]
    simp only [phiSummand, LinearMap.pi_apply]
    by_cases hca : Compat χ c ∧ Compat χ a
    · rw [dif_pos hca]
      by_cases hb : Compat χ b'
      · rw [dif_pos ⟨hca.1, hb⟩, dif_pos ⟨hb, hca.2⟩]
        simp only [LinearMap.smulRight_apply, AlgHom.toLinearMap_apply,
          ev_mulSummand _ _ _ χ hca.1 hca.2, if_pos hb, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.single_mul_single_same, smul_smul, mul_one, mul_comm]
      · rw [dif_neg fun h => hb h.2]
        simp only [LinearMap.smulRight_apply, AlgHom.toLinearMap_apply,
          ev_mulSummand _ _ _ χ hca.1 hca.2, if_neg hb, zero_smul, LinearMap.zero_apply,
          zero_mul]
    · rw [dif_neg hca]
      by_cases h1 : Compat χ c ∧ Compat χ b'
      · have h2 : ¬(Compat χ b' ∧ Compat χ a) := fun h => hca ⟨h1.1, h.2⟩
        simp [h2]
      · simp [h1]
  · rw [if_neg h, map_zero]
    simp only [phiSummand, LinearMap.pi_apply]
    split_ifs with h1 h2
    · have hne : (⟨b, h1.2⟩ : CobC χ) ≠ ⟨b', h2.1⟩ := fun e => h (congrArg Subtype.val e).symm
      simp only [LinearMap.smulRight_apply, Matrix.smul_mul, Matrix.mul_smul, Pi.zero_apply]
      rw [Matrix.single_mul_single_of_ne (h := hne), smul_zero, smul_zero]
    all_goals simp

open scoped Classical in
theorem phi_mul (x y : CobordismAlgebra ℚ (ℚ × ℚ) n) :
    phi (CobordismAlgebra.mul splitComul x y) = phi x * phi y := by
  have : (CobordismAlgebra.mul splitComul).compr₂ phi =
      (LinearMap.mul ℚ (Blocks n)).compl₁₂ (phi (n := n)) phi := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun x =>
      DirectSum.linearMap_ext ℚ fun q => LinearMap.ext fun y => ?_
    obtain ⟨c, b⟩ := p
    obtain ⟨b', a⟩ := q
    exact phi_mul_single c b b' a x y
  exact LinearMap.congr_fun₂ this x y

open scoped Classical in
theorem phi_one : phi (CobordismAlgebra.one ℚ (ℚ × ℚ) n) = 1 := by
  rw [CobordismAlgebra.one, finsum_eq_sum_of_fintype, map_sum]
  funext χ
  ext b' a'
  simp only [phi_single, phiSummand, LinearMap.pi_apply, Finset.sum_apply, and_self,
    Matrix.sum_apply]
  rw [Finset.sum_eq_single b'.1]
  · rw [dif_pos b'.2]
    simp [Matrix.single_apply, Matrix.one_apply]
  · intro a _ ha
    split_ifs with h
    · rw [LinearMap.smulRight_apply, Matrix.smul_apply, Matrix.single_apply,
        if_neg fun e => ha (congrArg Subtype.val e.1), smul_zero]
    · rfl
  · simp

open scoped Classical in
theorem phi_apply_entry (x : CobordismAlgebra ℚ (ℚ × ℚ) n) (χ : Fin (2 * n) → Bool)
    (b a : CobC χ) :
    phi x χ b a = ev (col χ (CobordismAlgebra.circles b.1 a.1)) (x (b.1, a.1)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | of p v =>
    rw [← DirectSum.lof_eq_of ℚ]
    change phi (CobordismAlgebra.single ℚ (ℚ × ℚ) p.1 p.2 v) χ b a = _
    rw [phi_single]
    by_cases hp : p = (b.1, a.1)
    · subst hp
      simp [phiSummand, dif_pos (And.intro b.2 a.2), DirectSum.lof_eq_of]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hp), map_zero]
      have hp' : ¬(p.1 = b.1 ∧ p.2 = a.1) := fun h => hp (Prod.ext h.1 h.2)
      simp only [phiSummand, LinearMap.pi_apply]
      split_ifs with h
      · rw [LinearMap.smulRight_apply, Matrix.smul_apply, Matrix.single_apply, if_neg, smul_zero]
        exact fun e => hp' ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩
      · rfl

open scoped Classical in
theorem phi_injective : Function.Injective (phi (n := n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine DFinsupp.ext fun p => ?_
  obtain ⟨b, a⟩ := p
  rw [DirectSum.zero_apply, eq_sum_ev (x (b, a))]
  refine Finset.sum_eq_zero fun σ _ => ?_
  let χ : Fin (2 * n) → Bool := fun i => σ (Quotient.mk _ i)
  have hb : Compat χ b := fun i j h =>
    congrArg σ (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr h)))
  have ha : Compat χ a := fun i j h =>
    congrArg σ (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl h)))
  have e := congrFun (congrFun (congrFun hx χ) ⟨b, hb⟩) ⟨a, ha⟩
  rw [phi_apply_entry] at e
  have hσ : col χ (CobordismAlgebra.circles b a) = σ := funext fun q => by
    simp only [col, χ, Quotient.out_eq]
  rw [hσ] at e
  rw [e]
  exact zero_smul ℚ _

open scoped Classical in
theorem phi_single_idem (χ : Fin (2 * n) → Bool) (b a : CobC χ) :
    phi (CobordismAlgebra.single ℚ (ℚ × ℚ) b.1 a.1
      (PiTensorProduct.tprod ℚ fun q => idem (col χ (CobordismAlgebra.circles b.1 a.1) q))) =
      Pi.single χ (Matrix.single b a 1) := by
  rw [phi_single]
  funext χ'
  simp only [phiSummand, LinearMap.pi_apply]
  by_cases h : χ' = χ
  · subst h
    rw [dif_pos ⟨b.2, a.2⟩, Pi.single_eq_same, LinearMap.smulRight_apply,
      AlgHom.toLinearMap_apply, ev_tprod_idem, if_pos rfl, one_smul]
  · rw [Pi.single_eq_of_ne h]
    split_ifs with h'
    · rw [LinearMap.smulRight_apply, AlgHom.toLinearMap_apply, ev_tprod_idem, if_neg,
        zero_smul]
      intro e
      apply h
      funext i
      have := congrFun e (Quotient.mk _ i)
      rw [col_mk (circles_const b.2 a.2), col_mk (circles_const h'.1 h'.2)] at this
      exact this.symm
    · rfl

open scoped Classical in
theorem phi_surjective : Function.Surjective (phi (n := n)) := by
  intro M
  refine ⟨∑ χ, ∑ b : CobC χ, ∑ a : CobC χ, M χ b a • CobordismAlgebra.single ℚ (ℚ × ℚ) b.1 a.1
    (PiTensorProduct.tprod ℚ fun q => idem (col χ (CobordismAlgebra.circles b.1 a.1) q)), ?_⟩
  simp only [map_sum, map_smul, phi_single_idem]
  conv_rhs => rw [← Finset.univ_sum_single M]
  refine Finset.sum_congr rfl fun χ _ => ?_
  conv_rhs => rw [Matrix.matrix_eq_sum_single (M χ)]
  change _ = LinearMap.single ℚ (fun χ => Matrix (CobC χ) (CobC χ) ℚ) χ _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show Matrix.single b a (M χ b a) = M χ b a • Matrix.single b a 1 by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
  rfl

/-- `Aₙ` of `ℚ × ℚ` is associative and unital for every `n`. -/
theorem isAlgebra_split : CobordismAlgebra.IsAlgebra splitComul where
  mul_assoc n x y z := phi_injective (by rw [phi_mul, phi_mul, phi_mul, phi_mul, mul_assoc])
  one_mul n x := phi_injective (by rw [phi_mul, phi_one, one_mul])
  mul_one n x := phi_injective (by rw [phi_mul, phi_one, mul_one])

open scoped ModuleCat.MonModuleEquivalenceAlgebra in
/-- The ring `Aₙ = toMon n` of `ℚ × ℚ` is `Π_χ Mat_{Cobₙ^χ}(ℚ)`. -/
def splitRingEquiv (n : ℕ) : (CobordismAlgebra.toMon isAlgebra_split n).X ≃+* Blocks n :=
  RingEquiv.ofBijective (R := (CobordismAlgebra.toMon isAlgebra_split n).X) (S := Blocks n)
    (F := (CobordismAlgebra.toMon isAlgebra_split n).X →+* Blocks n)
    { toFun := phi
      map_one' := (congrArg phi (one_smul ℚ (CobordismAlgebra.one ℚ (ℚ × ℚ) n))).trans phi_one
      map_mul' := phi_mul
      map_zero' := map_zero phi
      map_add' := map_add phi }
    ⟨phi_injective, phi_surjective⟩

end Split

section Sweet

open scoped ModuleCat.MonModuleEquivalenceAlgebra
open CategoryTheory.Limits MonoidalCategory

instance cobordismAlgebra_finite (n : ℕ) : Module.Finite ℚ (CobordismAlgebra ℚ (ℚ × ℚ) n) :=
  Module.Finite.of_injective (phi (n := n)) phi_injective

instance toMon_isSemisimpleRing (n : ℕ) :
    IsSemisimpleRing (CobordismAlgebra.toMon isAlgebra_split n).X :=
  RingEquiv.isSemisimpleRing (R := Blocks n) (splitRingEquiv n).symm

theorem isScalarTower_left {X Y : Mon (ModuleCat.{0} ℚ)} (M : Bimod X Y) :
    letI := M.leftModule
    IsScalarTower ℚ X.X M.X :=
  letI := M.leftModule
  ⟨fun r x v => show M.actLeft.hom ((r • x) ⊗ₜ v) = r • M.actLeft.hom (x ⊗ₜ v) by
    rw [← TensorProduct.smul_tmul', map_smul]⟩

theorem isScalarTower_right {X Y : Mon (ModuleCat.{0} ℚ)} (M : Bimod X Y) :
    letI := M.rightModule
    IsScalarTower ℚ Y.Xᵐᵒᵖ M.X :=
  letI := M.rightModule
  ⟨fun r y v => show M.actRight.hom (v ⊗ₜ (r • y).unop) = r • M.actRight.hom (v ⊗ₜ y.unop) by
    rw [MulOpposite.unop_smul, TensorProduct.tmul_smul, map_smul]⟩

/-- Over the semisimple `Aₖ` of `ℚ × ℚ`, a finite-dimensional bimodule is sweet. -/
theorem isSweet_of_finite {k l : ℕ} (M : Bimod (CobordismAlgebra.toMon isAlgebra_split k)
    (CobordismAlgebra.toMon isAlgebra_split l)) (hfin : Module.Finite ℚ M.X) :
    M.IsSweet := by
  let _ := M.leftModule
  let _ := M.rightModule
  let _ : SMulCommClass (CobordismAlgebra.toMon isAlgebra_split k).X
      (CobordismAlgebra.toMon isAlgebra_split l).Xᵐᵒᵖ M.X := ⟨fun x y v =>
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.middle_assoc) (x ⊗ₜ v ⊗ₜ y.unop)).symm⟩
  have := isScalarTower_left M
  have := isScalarTower_right M
  exact (⟨Module.Finite.of_restrictScalars_finite ℚ _ _,
    Module.projective_of_isSemisimpleRing _ _, Module.Finite.of_restrictScalars_finite ℚ _ _,
    Module.projective_of_isSemisimpleRing (CobordismAlgebra.toMon isAlgebra_split l).Xᵐᵒᵖ M.X⟩ :
    IsSweetBimodule (CobordismAlgebra.toMon isAlgebra_split k).X
      (CobordismAlgebra.toMon isAlgebra_split l).X M.X)

/-- A sweet bimodule over the `Aₖ` of `ℚ × ℚ` is finite-dimensional. -/
theorem finite_of_isSweet {k l : ℕ} (M : Bimod (CobordismAlgebra.toMon isAlgebra_split k)
    (CobordismAlgebra.toMon isAlgebra_split l)) (hM : M.IsSweet) : Module.Finite ℚ M.X := by
  let _ := M.leftModule
  have := isScalarTower_left M
  have : Module.Finite ℚ (CobordismAlgebra.toMon isAlgebra_split k).X :=
    cobordismAlgebra_finite k
  obtain ⟨_, -, -, -⟩ := hM
  exact Module.Finite.trans (CobordismAlgebra.toMon isAlgebra_split k).X M.X

attribute [local instance] Bimod.monBicategory

/-- Sweet bimodules over the `Aₖ` of `ℚ × ℚ` are closed under `⊗`. -/
theorem sweetClosed_split : CobordismAlgebra.SweetClosed isAlgebra_split where
  comp_mem f g hf hg := by
    have := finite_of_isSweet _ hf
    have := finite_of_isSweet _ hg
    have hπ := (ModuleCat.epi_iff_surjective (coequalizer.π (f.hom.actRight ▷ g.hom.X)
      ((α_ _ _ _).hom ≫ (f.hom.X ◁ g.hom.actLeft)))).mp inferInstance
    have : Module.Finite ℚ (f.hom.X ⊗ g.hom.X : ModuleCat ℚ) :=
      inferInstanceAs (Module.Finite ℚ (f.hom.X ⊗[ℚ] g.hom.X))
    exact isSweet_of_finite _ (Module.Finite.of_surjective _ hπ)

end Sweet

/-- `CobordismAlgebra.IsAlgebra` for Khovanov's §6.4 construction at the split commutative
Frobenius `ℚ`-algebra `A = ℚ × ℚ`, `ε(x, y) = x + y`, `Δ(e_b) = e_b ⊗ e_b`: the comultiplication
spreads a colour over a surface and a handle acts by `m(Δ 1) = 1`, and for every `n`,
`Aₙ ≅ Π_χ Mat_{Cobₙ^χ}(ℚ)` is associative with unit `Σ_a 1_a` (`splitRingEquiv`).
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered. -/
theorem isAlgebraRatProd : CobordismAlgebra.IsAlgebra splitComul :=
  isAlgebra_split

/-- `CobordismAlgebra.SweetClosed` at `A = ℚ × ℚ`, `Δ(e_b) = e_b ⊗ e_b`: `M ⊗_{Aₘ} N` of sweet
bimodules is sweet (`Aₙ ≅ Π_χ Mat_{Cobₙ^χ}(ℚ)` is semisimple, so sweet means finite-dimensional),
so the 2-category `B_A` of sweet bimodules is defined at this `A`.
See more: Khovanov, A functor-valued invariant of tangles, §2.6, after Definition 1, and §6.4. -/
theorem sweetClosedRatProd : CobordismAlgebra.SweetClosed isAlgebraRatProd :=
  sweetClosed_split

end CobordismBimodule.Sanity

