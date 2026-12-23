import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.UnitInterval

universe u v

open Quandles unitInterval

/-- An X-module, for a quandle `X`: an abelian group `A` with a map `ρ : X → Aut(A)` such that
`ρ(x ∗ y) = ρ(y)⁻¹ ρ(x) ρ(y)` for all `x, y`. The source writes `x^{±1} a` for `ρ(x)^{±1} a`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-module. -/
structure QuandleModule (X : Type u) [Quandle X] (A : Type v) [AddCommGroup A] where
  /-- The action `ρ : X → Aut(A)`. -/
  toFun : X → A ≃+ A
  /-- `ρ(x ∗ y) = ρ(y)⁻¹ ρ(x) ρ(y)`, where `x ∗ y = y ◃ x`. -/
  map_act' : ∀ (x y : X) (a : A), toFun (y ◃ x) a = (toFun y).symm (toFun x (toFun y a))

namespace QuandleModule

variable {X : Type u} [Quandle X] {A : Type v} [AddCommGroup A]

/-- An X-module is applied to `x : X` to give the automorphism `ρ(x)` of `A`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-module. -/
instance : CoeFun (QuandleModule X A) (fun _ => X → A ≃+ A) := ⟨toFun⟩

variable (X A) in
/-- The quandle 2-cochains `C_Q²(X; A)`: maps `g : X × X → A` (curried) with `g(x, x) = 0`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
def cochains₂ : AddSubgroup (X → X → A) where
  carrier := {g | ∀ x, g x x = 0}
  add_mem' {g h} hg hh := fun x => by simp only [Pi.add_apply, hg x, hh x, add_zero]
  zero_mem' _ := rfl
  neg_mem' {g} hg := fun x => by simp only [Pi.neg_apply, hg x, neg_zero]

variable (ρ : QuandleModule X A)

/-- The first twisted coboundary `d¹f(x, y) = y⁻¹(f(x) + x f(y) − f(y)) − f(x ∗ y)`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
def d₁₂ : (X → A) →+ (X → X → A) where
  toFun f x y := (ρ y).symm (f x + ρ x (f y) - f y) - f (y ◃ x)
  map_zero' := by ext; simp only [Pi.zero_apply, map_zero, add_zero, sub_self]
  map_add' f g := by ext x y; simp only [Pi.add_apply, map_add, map_sub]; abel

/-- The second twisted coboundary `d² : C_Q²(X; A) → C_Q³(X; A)`, `d²g(x, y, z) =
(y∗z)⁻¹(g(x,z) + (x∗z) g(y,z) − g(y,z)) − z⁻¹g(x,y) − g(x∗y, z) + g(x∗z, y∗z)`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
def d₂₃ : (X → X → A) →+ (X → X → X → A) where
  toFun g x y z := (ρ (z ◃ y)).symm (g x z + ρ (z ◃ x) (g y z) - g y z) - (ρ z).symm (g x y)
    - g (y ◃ x) z + g (z ◃ x) (z ◃ y)
  map_zero' := by ext; simp only [Pi.zero_apply, map_zero, add_zero, sub_self]
  map_add' g h := by ext x y z; simp only [Pi.add_apply, map_add, map_sub]; abel

/-- The quandle 2-cocycles: quandle 2-cochains in the kernel of `d²`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
def cocycles₂ : AddSubgroup (X → X → A) := cochains₂ X A ⊓ ρ.d₂₃.ker

/-- The quandle 2-coboundaries: the image of `d¹`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
def coboundaries₂ : AddSubgroup (X → X → A) := ρ.d₁₂.range

/-- The second quandle cohomology group with coefficients in the X-module `A`,
`HQ²(X; A) = ker d² / im d¹`: the cocycles modulo the coboundaries among them.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
abbrev H2 : Type (max u v) := ρ.cocycles₂ ⧸ ρ.coboundaries₂.addSubgroupOf ρ.cocycles₂

omit [Quandle X] in
/-- Membership in `C_Q²(X; A)` is vanishing on the diagonal.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
@[simp] theorem mem_cochains₂ {g : X → X → A} : g ∈ cochains₂ X A ↔ ∀ x, g x x = 0 := Iff.rfl

/-- The formula for `d¹`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
@[simp] theorem d₁₂_apply (f : X → A) (x y : X) :
    ρ.d₁₂ f x y = (ρ y).symm (f x + ρ x (f y) - f y) - f (y ◃ x) := rfl

/-- The formula for `d²`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-def-quandle-cohomology-with-twisted-x-module-coefficients. -/
@[simp] theorem d₂₃_apply (g : X → X → A) (x y z : X) : ρ.d₂₃ g x y z =
    (ρ (z ◃ y)).symm (g x z + ρ (z ◃ x) (g y z) - g y z) - (ρ z).symm (g x y)
      - g (y ◃ x) z + g (z ◃ x) (z ◃ y) := rfl

/-- The extension `A → Y → X` of a quandle `X` by a 2-cocycle `φ` with coefficients in the
X-module `A`: the set `Y = A × X`, with the quandle structure `Extension.instQuandle`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
def Extension (_φ : ρ.cocycles₂) : Type (max v u) := A × X

/-- The quandle structure `(a₁, x₁) ∗ (a₂, x₂) = (x₂⁻¹(a₁ + x₁ a₂ − a₂) + φ(x₁, x₂), x₁ ∗ x₂)` on
`A × X`; it is self-distributive because `d²φ = 0` and idempotent because `φ(x, x) = 0`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
instance Extension.instQuandle (φ : ρ.cocycles₂) : Quandle (ρ.Extension φ) where
  act (p q : A × X) := ((ρ p.2).symm (q.1 + ρ q.2 p.1 - p.1) + (φ : X → X → A) q.2 p.2, p.2 ◃ q.2)
  self_distrib := by
    rintro ⟨c, z⟩ ⟨b, y⟩ ⟨a, x⟩
    refine Prod.ext ?_ Shelf.self_distrib
    dsimp only
    have hρ : ∀ (u w : X) (d : A), ρ (w ◃ u) d = (ρ w).symm (ρ u (ρ w d)) := ρ.map_act'
    have hρ' : ∀ (u w : X) (d : A), (ρ (w ◃ u)).symm d = (ρ w).symm ((ρ u).symm (ρ w d)) := by
      intro u w d
      rw [AddEquiv.symm_apply_eq, hρ]
      simp only [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
    have h := congrFun (congrFun (congrFun
      (AddMonoidHom.mem_ker.mp (AddSubgroup.mem_inf.mp φ.2).2) x) y) z
    simp only [d₂₃_apply, Pi.zero_apply] at h
    simp only [hρ, hρ', map_add, map_sub, AddEquiv.apply_symm_apply,
      AddEquiv.symm_apply_apply] at h ⊢
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  invAct (p q : A × X) := (ρ p.2 (q.1 - (φ : X → X → A) (p.2 ◃⁻¹ q.2) p.2)
    - ρ (p.2 ◃⁻¹ q.2) p.1 + p.1, p.2 ◃⁻¹ q.2)
  left_inv := by
    rintro ⟨b, y⟩ ⟨a, x⟩
    refine Prod.ext ?_ (Rack.invAct_act_eq y x)
    dsimp only
    rw [Rack.invAct_act_eq, add_sub_cancel_right, AddEquiv.apply_symm_apply]
    abel
  right_inv := by
    rintro ⟨b, y⟩ ⟨a, x⟩
    refine Prod.ext ?_ (Rack.act_invAct_eq y x)
    dsimp only
    have key : ∀ c d e : A, c - d + e + d - e = c := fun _ _ _ => by abel
    rw [key, AddEquiv.symm_apply_apply, sub_add_cancel]
  fix := by
    rintro ⟨a, x⟩
    refine Prod.ext ?_ Quandle.fix
    dsimp only
    rw [add_sub_cancel_left, AddEquiv.symm_apply_apply,
      mem_cochains₂.mp (AddSubgroup.mem_inf.mp φ.2).1 x, add_zero]

/-- The projection `Y = A × X → X` of the extension, a quandle homomorphism.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
def Extension.proj (φ : ρ.cocycles₂) : ρ.Extension φ →◃ X := ⟨Prod.snd, rfl⟩

/-- The element `(a, x)` of the extension `Y = A × X`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
def Extension.mk (φ : ρ.cocycles₂) (a : A) (x : X) : ρ.Extension φ := (a, x)

variable {ρ} in
/-- The `A`-coordinate `a` of an element `(a, x)` of the extension.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
def Extension.fst {φ : ρ.cocycles₂} (p : ρ.Extension φ) : A := Prod.fst (α := A) (β := X) p

variable {ρ} in
/-- The `X`-coordinate `x` of an element `(a, x)` of the extension.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
def Extension.snd {φ : ρ.cocycles₂} (p : ρ.Extension φ) : X := Prod.snd (α := A) (β := X) p

/-- The quandle operation of the extension, in the source's order `p ∗ q = q ◃ p`:
`(a₁, x₁) ∗ (a₂, x₂) = (x₂⁻¹(a₁ + x₁ a₂ − a₂) + φ(x₁, x₂), x₁ ∗ x₂)`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
theorem Extension.mk_act_mk (φ : ρ.cocycles₂) (a₁ a₂ : A) (x₁ x₂ : X) :
    Extension.mk ρ φ a₂ x₂ ◃ Extension.mk ρ φ a₁ x₁ =
      Extension.mk ρ φ ((ρ x₂).symm (a₁ + ρ x₁ a₂ - a₂) + (φ : X → X → A) x₁ x₂) (x₂ ◃ x₁) :=
  rfl

/-- The projection of `(a, x)` is `x`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
@[simp] theorem Extension.proj_mk (φ : ρ.cocycles₂) (a : A) (x : X) :
    Extension.proj ρ φ (Extension.mk ρ φ a x) = x := rfl

/-- The `A`-coordinate of `(a, x)` is `a`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
@[simp] theorem Extension.fst_mk (φ : ρ.cocycles₂) (a : A) (x : X) :
    (Extension.mk ρ φ a x).fst = a := rfl

/-- The `X`-coordinate of `(a, x)` is `x`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
@[simp] theorem Extension.snd_mk (φ : ρ.cocycles₂) (a : A) (x : X) :
    (Extension.mk ρ φ a x).snd = x := rfl

variable {ρ} in
/-- Every element of the extension is `(p.fst, p.snd)`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (prose, p. 464).
Catalogue: qt-con-abelian-extension-of-a-quandle-by-an-x-module. -/
@[simp] theorem Extension.mk_fst_snd {φ : ρ.cocycles₂} (p : ρ.Extension φ) :
    Extension.mk ρ φ p.fst p.snd = p := rfl

end QuandleModule

namespace RackSpace

/-- The face maps of the rack space's semi-cubical nerve, whose `n`-cubes are the tuples
`(x₁, …, xₙ)` of elements of the rack: the front face `∂ᵢ⁰` deletes `xᵢ`, and the back face
`∂ᵢ¹` deletes `xᵢ` and acts by it on the earlier entries,
`∂ᵢ¹(x₁, …, xₙ) = (x₁ ∗ xᵢ, …, xᵢ₋₁ ∗ xᵢ, xᵢ₊₁, …, xₙ)`; `ε = true` is the back face.
See more: ohtsuki-problems-invariants, §5.6, unnumbered (prose, p. 465).
Catalogue: qt-con-rack-space. -/
def face {X : Type u} [Rack X] {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (x : Fin (n + 1) → X)
    (k : Fin n) : X := if ε ∧ k.castSucc < i then x i ◃ x k.castSucc else x (i.succAbove k)

/-- The gluing relation of the realisation: the point `t` of the cube `∂ᵢ^ε x` is the point of
the cube `x` with `t` and `ε` inserted as the `i`-th coordinate.
See more: ohtsuki-problems-invariants, §5.6, unnumbered (prose, p. 465).
Catalogue: qt-con-rack-space. -/
inductive Rel (X : Type u) [Rack X] :
    (Σ n : ℕ, Σ _ : Fin n → X, Fin n → I) → (Σ n : ℕ, Σ _ : Fin n → X, Fin n → I) → Prop
  | glue {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (x : Fin (n + 1) → X) (t : Fin n → I) :
      Rel X ⟨n, face i ε x, t⟩
        ⟨n + 1, x, Fin.insertNth (α := fun _ => I) i (if ε then 1 else 0) t⟩

end RackSpace

/-- The rack space `BX` of a rack `X` (Fenn–Rourke–Sanderson): one `n`-cube `Iⁿ` for every
`(x₁, …, xₙ) ∈ Xⁿ`, glued along the faces `RackSpace.face`; the classifying space of the rack,
with the quotient topology. It has a single `0`-cell.
See more: ohtsuki-problems-invariants, §5.6, unnumbered (prose, p. 465).
Catalogue: qt-con-rack-space. -/
def RackSpace (X : Type u) [Rack X] : Type u := Quot (RackSpace.Rel X)

/-- The topology of the rack space: the quotient topology, from its construction as a quotient
(`Quot`) of a space glued from cubes.
See more: ohtsuki-problems-invariants, §5.6, unnumbered (prose, p. 465).
Catalogue: qt-con-rack-space. -/
instance (X : Type u) [Rack X] : TopologicalSpace (RackSpace X) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The base point of the rack space: its unique `0`-cell, the empty tuple.
See more: ohtsuki-problems-invariants, §5.6, unnumbered (prose, p. 465).
Catalogue: qt-con-rack-space. -/
def RackSpace.basepoint (X : Type u) [Rack X] : RackSpace X := Quot.mk _ ⟨0, Fin.elim0, Fin.elim0⟩
