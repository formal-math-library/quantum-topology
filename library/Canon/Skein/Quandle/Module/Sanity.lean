import Canon.Skein.Quandle.Module
import Mathlib.Tactic.FinCases

universe u v

open Quandles unitInterval

/-- The cyclic rack on `ZMod 2`, `x ∗ y = x + 1` (Mathlib: `y ◃ x = x + 1`). -/
abbrev CyclicRackTwo : Type := ZMod 2

/-- The rack structure of `CyclicRackTwo`. -/
instance : Rack CyclicRackTwo where
  act _ x := x + 1
  self_distrib := rfl
  invAct _ x := x - 1
  left_inv _ x := add_sub_cancel_right x 1
  right_inv _ x := sub_add_cancel x 1

/-- Every quandle is a rack, and some rack is not a quandle: in the cyclic rack on `ℤ/2`,
`x ∗ x = x` fails, so the rack axioms are the quandle axioms without idempotency. -/
theorem Rack.quandle_isRack_and_exists_not_idempotent :
    (∀ (Q : Type) [Quandle Q], Nonempty (Rack Q)) ∧
      ∃ (R : Type) (_ : Rack R) (x : R), x ◃ x ≠ x :=
  ⟨fun _ _ => ⟨inferInstance⟩, CyclicRackTwo, inferInstance, 0, by decide⟩

/-- The trivial action `ρ(x) = id_A` makes any abelian group an X-module. -/
theorem QuandleModule.exists_trivial (X : Type u) [Quandle X] (A : Type v) [AddCommGroup A] :
    ∃ ρ : QuandleModule X A, ∀ x, ρ x = AddEquiv.refl A :=
  ⟨⟨fun _ => AddEquiv.refl A, fun _ _ _ => rfl⟩, fun _ => rfl⟩

/-- The automorphism `f ↦ (k ↦ f (k ∗ x))` of `X → ℤ`. -/
def regularAut {X : Type u} [Quandle X] (x : X) : (X → ℤ) ≃+ (X → ℤ) where
  toFun f k := f (x ◃ k)
  invFun f k := f (x ◃⁻¹ k)
  left_inv f := funext fun k => congrArg f (Rack.act_invAct_eq x k)
  right_inv f := funext fun k => congrArg f (Rack.invAct_act_eq x k)
  map_add' _ _ := rfl

/-- For every quandle `X`, the functions `X → ℤ` with `(ρ(x) f)(k) = f(k ∗ x)` form an X-module:
the law `ρ(x ∗ y) = ρ(y)⁻¹ ρ(x) ρ(y)` is right self-distributivity. -/
theorem QuandleModule.exists_regular (X : Type u) [Quandle X] :
    ∃ ρ : QuandleModule X (X → ℤ), ∀ (x k : X) (f : X → ℤ), ρ x f k = f (x ◃ k) := by
  refine ⟨⟨regularAut, fun x y a => funext fun k => ?_⟩, fun _ _ _ => rfl⟩
  show a ((y ◃ x) ◃ k) = a (y ◃ x ◃ y ◃⁻¹ k)
  rw [Shelf.self_distrib, Rack.act_invAct_eq]

namespace QuandleModule

variable {X : Type u} [Quandle X] {A : Type v} [AddCommGroup A] (ρ : QuandleModule X A)

/-- `d¹f` vanishes on the diagonal, so `d¹` lands in the quandle 2-cochains. -/
theorem d₁₂_mem_cochains₂ (f : X → A) : ρ.d₁₂ f ∈ cochains₂ X A :=
  mem_cochains₂.mpr fun x => by
    rw [d₁₂_apply, add_sub_cancel_left, AddEquiv.symm_apply_apply, Quandle.fix, sub_self]

/-- `d² ∘ d¹ = 0`, so the coboundaries are cocycles and `HQ²(X; A) = ker d² / im d¹`. -/
theorem d₂₃_comp_d₁₂ (f : X → A) : ρ.d₂₃ (ρ.d₁₂ f) = 0 := by
  have hρ : ∀ (u w : X) (d : A), ρ (w ◃ u) d = (ρ w).symm (ρ u (ρ w d)) := ρ.map_act'
  have hρ' : ∀ (u w : X) (d : A), (ρ (w ◃ u)).symm d = (ρ w).symm ((ρ u).symm (ρ w d)) := by
    intro u w d
    rw [AddEquiv.symm_apply_eq, hρ]
    simp only [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  funext x y z
  have hsd : z ◃ y ◃ x = (z ◃ y) ◃ z ◃ x := Shelf.self_distrib
  simp only [d₂₃_apply, d₁₂_apply, Pi.zero_apply, hsd, hρ, hρ', map_add, map_sub,
    AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  abel

/-- Over a one-point quandle every quandle 2-cochain vanishes, so `HQ²(X; A) = 0` for every
X-module `A` (rack cochains, without the diagonal condition, would give `A`). -/
theorem H2_subsingleton_of_subsingleton [Subsingleton X] : Subsingleton ρ.H2 := by
  have hz : ∀ φ : ρ.cocycles₂, (φ : X → X → A) = 0 := fun φ => funext fun x => funext fun y => by
    rw [Subsingleton.elim y x]; exact mem_cochains₂.mp (AddSubgroup.mem_inf.mp φ.2).1 x
  refine ⟨fun p q => QuotientAddGroup.induction_on p fun a => ?_⟩
  refine QuotientAddGroup.induction_on q fun b => ?_
  exact congrArg _ (Subtype.ext ((hz a).trans (hz b).symm))

/-- Changing the section `(a, x) ↦ (a + f(x), x)` changes the cocycle by the coboundary `d¹f`:
if `ψ = φ + d¹f`, then `(a, x) ↦ (a + f(x), x)` is a quandle map from the `ψ`-extension to the
`φ`-extension. -/
theorem Extension.exists_hom_of_eq_add_d₁₂ (φ ψ : ρ.cocycles₂) (f : X → A)
    (h : (ψ : X → X → A) = φ + ρ.d₁₂ f) :
    ∃ e : ρ.Extension ψ →◃ ρ.Extension φ,
      ∀ (a : A) (x : X), e (Extension.mk ρ ψ a x) = Extension.mk ρ φ (a + f x) x := by
  refine ⟨⟨fun p => Extension.mk ρ φ (p.fst + f p.snd) p.snd, ?_⟩, fun _ _ => rfl⟩
  intro p q
  rw [← Extension.mk_fst_snd p, ← Extension.mk_fst_snd q]
  generalize p.fst = b, p.snd = y, q.fst = a, q.snd = x
  simp only [Extension.mk_act_mk, Extension.fst_mk, Extension.snd_mk]
  congr 1
  have hψ := congrFun (congrFun h x) y
  simp only [Pi.add_apply, d₁₂_apply] at hψ
  rw [hψ]
  simp only [map_add, map_sub]
  abel

/-- With trivial coefficients and the zero cocycle the extension is the product of `X` with the
trivial quandle `A`: `(a₁, x₁) ∗ (a₂, x₂) = (a₁, x₁ ∗ x₂)`. -/
theorem Extension.act_trivial_zero (a b : A) (x y : X) :
    let τ : QuandleModule X A := ⟨fun _ => AddEquiv.refl A, fun _ _ _ => rfl⟩
    Extension.mk τ 0 b y ◃ Extension.mk τ 0 a x = Extension.mk τ 0 a (y ◃ x) := by
  intro τ
  rw [Extension.mk_act_mk]
  simp only [AddEquiv.refl_symm, AddEquiv.refl_apply, add_sub_cancel_right,
    ZeroMemClass.coe_zero, Pi.zero_apply, add_zero, τ]

end QuandleModule

namespace RackSpace

/-- The rack space of the empty rack is a point: its only cube is the `0`-cube. -/
theorem eq_basepoint_of_isEmpty (X : Type u) [Rack X] [IsEmpty X] (p : RackSpace X) :
    p = basepoint X := by
  obtain ⟨⟨n, x, t⟩⟩ := p
  cases n with
  | zero => rw [Subsingleton.elim x Fin.elim0, Subsingleton.elim t Fin.elim0]; rfl
  | succ n => exact isEmptyElim (x 0)

/-- In the square `(x, y)`, the edge at second coordinate `1` is glued to the edge `x ∗ y`:
`(x, y; s, 1) = (x ∗ y; s)`, while the edge at `0` is glued to `x`. -/
theorem mk_two_back (X : Type u) [Rack X] (x y : X) (s : I) :
    (Quot.mk _ ⟨2, ![x, y], ![s, 1]⟩ : RackSpace X) = Quot.mk _ ⟨1, ![y ◃ x], ![s]⟩ := by
  have h1 : face (1 : Fin 2) true ![x, y] = ![y ◃ x] := by funext k; fin_cases k; rfl
  have h2 :
      Fin.insertNth (α := fun _ => I) (1 : Fin 2) (if true then 1 else 0) ![s] = ![s, 1] := by
    funext k; fin_cases k <;> rfl
  have := Rel.glue (1 : Fin 2) true ![x, y] ![s]
  rw [h1, h2] at this
  exact (Quot.sound this).symm

/-- A cubical identity in degree 3, `∂₁¹ ∂₂¹ = ∂₁¹ ∂₁¹` (indices from `0`): on `(x₀, x₁, x₂)` both
sides are `(x₀ ∗ x₂) ∗ (x₁ ∗ x₂) = (x₀ ∗ x₁) ∗ x₂`, which is right self-distributivity. -/
theorem face_face_three (X : Type u) [Rack X] (x : Fin 3 → X) :
    face (1 : Fin 2) true (face (2 : Fin 3) true x) =
      face (1 : Fin 2) true (face (1 : Fin 3) true x) := by
  funext k
  fin_cases k
  show (x 2 ◃ x 1) ◃ (x 2 ◃ x 0) = x 2 ◃ (x 1 ◃ x 0)
  exact Shelf.self_distrib.symm

end RackSpace

namespace QuandleModule

/-- The transposition `(1 2)` of `S_3` on the root lattice `{v ∈ ℤ³ : v₁ + v₂ + v₃ = 0}`
reduced mod `3`, in the basis `e₁ − e₂, e₂ − e₃`: `(a, b) ↦ (−a + b, b)`. -/
def stdReflZero : ZMod 3 × ZMod 3 ≃+ ZMod 3 × ZMod 3 where
  toFun p := (-p.1 + p.2, p.2)
  invFun p := (-p.1 + p.2, p.2)
  left_inv p := Prod.ext (show -(-p.1 + p.2) + p.2 = p.1 by abel) rfl
  right_inv p := Prod.ext (show -(-p.1 + p.2) + p.2 = p.1 by abel) rfl
  map_add' p q :=
    Prod.ext (show -(p.1 + q.1) + (p.2 + q.2) = -p.1 + p.2 + (-q.1 + q.2) by abel) rfl

/-- The transposition `(2 3)` in the same basis: `(a, b) ↦ (a, a − b)`. -/
def stdReflOne : ZMod 3 × ZMod 3 ≃+ ZMod 3 × ZMod 3 where
  toFun p := (p.1, p.1 - p.2)
  invFun p := (p.1, p.1 - p.2)
  left_inv p := Prod.ext rfl (show p.1 - (p.1 - p.2) = p.2 by abel)
  right_inv p := Prod.ext rfl (show p.1 - (p.1 - p.2) = p.2 by abel)
  map_add' p q :=
    Prod.ext rfl (show p.1 + q.1 - (p.2 + q.2) = p.1 - p.2 + (q.1 - q.2) by abel)

/-- The transposition `(1 3)` in the same basis: `(a, b) ↦ (−b, −a)`. -/
def stdReflTwo : ZMod 3 × ZMod 3 ≃+ ZMod 3 × ZMod 3 where
  toFun p := (-p.2, -p.1)
  invFun p := (-p.2, -p.1)
  left_inv p := Prod.ext (neg_neg p.1) (neg_neg p.2)
  right_inv p := Prod.ext (neg_neg p.1) (neg_neg p.2)
  map_add' p q := Prod.ext (neg_add (p.2) (q.2)) (neg_add (p.1) (q.1))

/-- The three transpositions of `S_3 ≅ D_3` indexed by the elements of `R_3`:
`s_0 = (1 2)`, `s_1 = (2 3)`, `s_2 = (1 3)`. -/
def stdRefl (x : ZMod 3) : ZMod 3 × ZMod 3 ≃+ ZMod 3 × ZMod 3 :=
  if x = 0 then stdReflZero else if x = 1 then stdReflOne else stdReflTwo

/-- Helper, the X-module law in the source's form `ρ(x ∗ y) = ρ(y)⁻¹ ρ(x) ρ(y)` for `s`, with
`x ∗ y = 2y − x` in `R_3`: conjugating a transposition by another gives the third one, and by
itself gives itself. A finite check (`3 · 3 · 9` cases). -/
theorem stdRefl_act (x y : ZMod 3) (a : ZMod 3 × ZMod 3) :
    stdRefl (2 * y - x) a = (stdRefl y).symm (stdRefl x (stdRefl y a)) := by
  revert x y a
  decide

/-- `s_x` moves `(1, 0)` for every `x`, so no `s_x` is the identity. -/
theorem stdRefl_apply_ne (x : ZMod 3) : stdRefl x (1, 0) ≠ (1, 0) := by
  revert x
  decide

/-- `s_0 ≠ s_1`; they differ on `(1, 0)`. -/
theorem stdRefl_zero_ne_one : stdRefl 0 ≠ stdRefl 1 := fun h =>
  absurd (congrArg (fun e : ZMod 3 × ZMod 3 ≃+ ZMod 3 × ZMod 3 => e (1, 0)) h) (by decide)

/-- The standard two-dimensional X-module of the dihedral quandle `R_3 = Quandle.Dihedral 3`:
`A = ZMod 3 × ZMod 3` with `ρ(x) = s_x`, the three transpositions of `S_3 ≅ D_3` in the standard
representation (root lattice of `A_2` reduced mod `3`); the law `ρ(x ∗ y) = ρ(y)⁻¹ ρ(x) ρ(y)` is
`stdRefl_act`. A genuine X-module of rank two over `ZMod 3`: non-constant
(`dihedralThreeStd_zero_ne_one`) and with no `ρ(x)` the identity (`dihedralThreeStd_ne_refl`). See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464). -/
def dihedralThreeStd : QuandleModule (Quandle.Dihedral 3) (ZMod 3 × ZMod 3) where
  toFun x := stdRefl x
  map_act' x y a := stdRefl_act x y a

/-- `dihedralThreeStd` separates quandle elements: `ρ(0) ≠ ρ(1)`. -/
theorem dihedralThreeStd_zero_ne_one :
    dihedralThreeStd (0 : ZMod 3) ≠ dihedralThreeStd (1 : ZMod 3) :=
  stdRefl_zero_ne_one

/-- No `ρ(x)` of `dihedralThreeStd` is the identity: every `s_x` moves `(1, 0)`. -/
theorem dihedralThreeStd_ne_refl (x : Quandle.Dihedral 3) :
    dihedralThreeStd x ≠ AddEquiv.refl (ZMod 3 × ZMod 3) := fun h =>
  stdRefl_apply_ne x (congrArg (fun e : ZMod 3 × ZMod 3 ≃+ ZMod 3 × ZMod 3 => e (1, 0)) h)

/-- The regular X-module of `R_3`: the functions `R_3 → ℤ` with `(ρ(x) f)(k) = f(k ∗ x)`
(`exists_regular` at `X = Quandle.Dihedral 3`; the law is right self-distributivity), a second
genuine X-module, free of rank three over `ℤ` and non-constant (`dihedralThreeRegular_zero_ne_one`). See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464). -/
def dihedralThreeRegular : QuandleModule (Quandle.Dihedral 3) (Quandle.Dihedral 3 → ℤ) where
  toFun := regularAut
  map_act' x y a := funext fun k => by
    show a ((y ◃ x) ◃ k) = a (y ◃ x ◃ y ◃⁻¹ k)
    rw [Shelf.self_distrib, Rack.act_invAct_eq]

/-- `dihedralThreeRegular` separates quandle elements: on the indicator function `δ₀` of `0`,
`(ρ(0) δ₀)(0) = δ₀(0 ∗ 0) = 1` while `(ρ(1) δ₀)(0) = δ₀(0 ∗ 1) = δ₀(2) = 0`. -/
theorem dihedralThreeRegular_zero_ne_one :
    dihedralThreeRegular (0 : ZMod 3) ≠ dihedralThreeRegular (1 : ZMod 3) := fun h =>
  absurd (congrFun (congrArg (fun e : (Quandle.Dihedral 3 → ℤ) ≃+ (Quandle.Dihedral 3 → ℤ) =>
    e (fun k : ZMod 3 => if k = 0 then (1 : ℤ) else 0)) h) (0 : ZMod 3)) (by decide)

def dihedralThreeTrivial : QuandleModule (Quandle.Dihedral 3) (ZMod 3 × ZMod 3) :=
  ⟨fun _ => AddEquiv.refl _, fun _ _ _ => rfl⟩

end QuandleModule

/-- Mathlib's `Rack` is the source's rack, a quandle with axiom (1) omitted: a binary operation
`x ∗ y` on `R` is the operation of a `Rack` structure (Mathlib's `y ◃ x = x ∗ y`) iff every right
translation `x ↦ x ∗ y` is bijective (axiom (2)) and `(x ∗ y) ∗ z = (x ∗ z) ∗ (y ∗ z)`
(axiom (3)); idempotency `x ∗ x = x` (axiom (1)) is not required.
Catalogue: qt-def-rack. -/
theorem rack_agreement {R : Type u} (op : R → R → R) :
    (∃ r : Rack R, ∀ x y : R, @Shelf.act R r.toShelf y x = op x y) ↔
      (∀ y : R, Function.Bijective fun x => op x y) ∧
        ∀ x y z : R, op (op x y) z = op (op x z) (op y z) := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨fun y => ?_, fun x y z => ?_⟩
    · have hf : (fun x => op x y) = fun x => @Shelf.act R r.toShelf y x :=
        funext fun x => (h x y).symm
      rw [hf]
      exact (@Rack.act' R r y).bijective
    · simp only [← h]
      exact @Shelf.self_distrib R r.toShelf z y x
  · rintro ⟨hb, hd⟩
    refine ⟨{ act := fun y x => op x y
              self_distrib := fun {x y z} => hd z y x
              invAct := fun y => (Equiv.ofBijective _ (hb y)).symm
              left_inv := fun y x => Equiv.ofBijective_symm_apply_apply _ (hb y) x
              right_inv := fun y x => Equiv.ofBijective_apply_symm_apply _ (hb y) x }, ?_⟩
    intro x y
    rfl

