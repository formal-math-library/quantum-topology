import Canon.Skein.Quandle.Knot
import Canon.Skein.Quandle.Module

open Quandles Topology
open scoped Manifold

noncomputable section

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Quandle

/-- The element `i` of the trivial quandle `T_2`. -/
private def t2 (i : Fin 2) : Trivial (Fin 2) := i

/-- The residue of an element of the trivial quandle `T_2`. -/
private def t2res (x : Trivial (Fin 2)) : Fin 2 := x

/-- The indicator `χ_{(0,1)}` of the pair `(0, 1)` of `T_2`. -/
private def chi (x y : Trivial (Fin 2)) : ℤ := if t2res x = 0 ∧ t2res y = 1 then 1 else 0

/-- `χ_{(0,1)}` is a quandle 2-cocycle of `T_2` (on a trivial quandle `d₂ = 0`). -/
private def chiCocycle : cocycles₂ (Trivial (Fin 2)) ℤ :=
  ⟨chi, AddSubgroup.mem_inf.mpr ⟨fun x => by
      unfold chi
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) (by decide)
      · rfl,
    AddMonoidHom.mem_ker.mpr (funext fun x => funext fun y => funext fun z => by
      change chi x z - chi x y - chi x z + chi x y = 0
      abel)⟩⟩

/-- Non-instance: a cochain nonzero on the diagonal is not in `C²_Q`, and each of the two
conditions of `C³_Q` is needed (`g(x,y,y) ≠ 0` but `g(x,x,y) = 0`, and conversely).
Catalogue: qt-def-quandle-cochain-complex. -/
theorem cochains_conditions_needed :
    (fun _ _ => (1 : ℤ)) ∉ cochains₂ (Trivial (Fin 2)) ℤ ∧
    (fun x y _ => if t2res x = t2res y then (0 : ℤ) else 1) ∉ cochains₃ (Trivial (Fin 2)) ℤ ∧
    (fun _ y z => if t2res y = t2res z then (0 : ℤ) else 1) ∉ cochains₃ (Trivial (Fin 2)) ℤ := by
  refine ⟨fun h => one_ne_zero (h (t2 0)), fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero (α := ℤ) (by
      simpa only [one_ne_zero, t2res, t2, Fin.isValue, zero_ne_one, ↓reduceIte] using
        (h (t2 0) (t2 1)).2)
  · exact one_ne_zero (α := ℤ) (by
      simpa only [one_ne_zero, t2res, t2, Fin.isValue, zero_ne_one, ↓reduceIte] using
        (h (t2 0) (t2 1)).1)

/-- `d₁` lands in `C²_Q`: `d₁ f(x, x) = f(x) − f(x ∗ x) = 0`.
Catalogue: qt-def-quandle-cochain-complex. -/
theorem coboundary₁_mem_cochains₂ {X A : Type*} [Quandle X] [AddCommGroup A] (f : X → A) :
    coboundary₁ f ∈ cochains₂ X A := fun x => by
  change f x - f (x ◃ x) = 0
  rw [Quandle.fix, sub_self]

/-- Computation on `R_3`: for `f = id : R_3 → ℤ/3`, `d₁ f(0, 1) = 0 − (0 ∗ 1) = 0 − 2 = 1`.
Catalogue: qt-def-quandle-coboundary-operator. -/
theorem coboundary₁_dihedral_three :
    coboundary₁ (X := Dihedral 3) (A := ZMod 3) (fun x => @id (ZMod 3) x) (0 : ZMod 3) (1 : ZMod 3)
      = 1 := by
  change (0 : ZMod 3) - (2 * 1 - 0) = 1
  decide

/-- `d₂ ∘ d₁ = 0` (self-distributivity `(x ∗ y) ∗ z = (x ∗ z) ∗ (y ∗ z)`).
Catalogue: qt-def-quandle-coboundary-operator. -/
theorem coboundary₂_coboundary₁ {X A : Type*} [Quandle X] [AddCommGroup A] (f : X → A) :
    coboundary₂ (coboundary₁ f) = 0 := by
  funext x y z
  change f x - f (z ◃ x) - (f x - f (y ◃ x)) - (f (y ◃ x) - f (z ◃ y ◃ x)) +
    (f (z ◃ x) - f ((z ◃ y) ◃ z ◃ x)) = 0
  rw [← Shelf.self_distrib]
  abel

/-- `d₂` maps `C²_Q` into `C³_Q`.
Catalogue: qt-def-quandle-coboundary-operator. -/
theorem coboundary₂_mem_cochains₃ {X A : Type*} [Quandle X] [AddCommGroup A] {g : X → X → A}
    (hg : g ∈ cochains₂ X A) : coboundary₂ g ∈ cochains₃ X A := by
  have hg' : ∀ x, g x x = 0 := hg
  intro x y
  refine ⟨?_, ?_⟩
  · change g x y - g x x - g (x ◃ x) y + g (y ◃ x) (y ◃ x) = 0
    rw [Quandle.fix, hg', hg']
    abel
  · change g x y - g x y - g (y ◃ x) y + g (y ◃ x) (y ◃ y) = 0
    rw [Quandle.fix]
    abel

/-- `H²_Q(T_2; ℤ) ≠ 0`: on a trivial quandle `d₁ = 0`, and `χ_{(0,1)}` is a nonzero cocycle.
Catalogue: qt-def-quandle-cohomology. -/
theorem cohomology₂_trivial_two_nontrivial : Nontrivial (cohomology₂ (Trivial (Fin 2)) ℤ) := by
  refine ⟨⟨QuotientAddGroup.mk chiCocycle, 0, fun h => ?_⟩⟩
  obtain ⟨f, hf⟩ := AddMonoidHom.mem_range.mp
    (AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp h))
  have := congrFun (congrFun hf (t2 0)) (t2 1)
  change f (t2 0) - f (t2 0) = chi (t2 0) (t2 1) at this
  rw [sub_self] at this
  exact absurd this (by decide)

/-- Degenerate case: `H²_Q` of a one-element quandle vanishes (`C²_Q = 0`).
Catalogue: qt-def-quandle-cohomology. -/
theorem cohomology₂_subsingleton_of_unique (X A : Type*) [Quandle X] [Unique X] [AddCommGroup A] :
    Subsingleton (cohomology₂ X A) := by
  have h : ∀ a : cocycles₂ X A, a = 0 := fun a => Subtype.ext <| funext fun x => funext fun y => by
    have ha : ∀ x, (a : X → X → A) x x = 0 := (AddSubgroup.mem_inf.mp a.2).1
    rw [Subsingleton.elim y x, ha]
    rfl
  exact ⟨fun a b => QuotientAddGroup.induction_on a fun a => QuotientAddGroup.induction_on b
    fun b => by rw [h a, h b]⟩

/-- The residue of an element of the dihedral quandle `R_3`. -/
private def r3res (x : Dihedral 3) : ZMod 3 := x

/-- Non-instance: the indicator `χ_{(0,1)}` of `(0, 1)` on `R_3` (`x ∗ y = 2y − x`) lies in
`C²_Q(R_3; ℤ/3)` but is not a cocycle: `d₂χ(0, 1, 2) = χ(0,2) − χ(0,1) − χ(2,2) + χ(1,0) = −1`.
Catalogue: qt-def-quandle-cohomology. -/
theorem exists_mem_cochains₂_not_mem_cocycles₂_dihedral_three :
    ∃ g ∈ cochains₂ (Dihedral 3) (ZMod 3), g ∉ cocycles₂ (Dihedral 3) (ZMod 3) := by
  refine ⟨fun x y => if r3res x = 0 ∧ r3res y = 1 then 1 else 0, fun x => ?_, fun h => ?_⟩
  · change (if r3res x = 0 ∧ r3res x = 1 then (1 : ZMod 3) else 0) = 0
    split_ifs with hx
    · exact absurd (hx.1.symm.trans hx.2) (by decide)
    · rfl
  · have h0 := congrFun (congrFun (congrFun (AddMonoidHom.mem_ker.mp
      (AddSubgroup.mem_inf.mp h).2) (0 : ZMod 3)) (1 : ZMod 3)) (2 : ZMod 3)
    change (if r3res (0 : ZMod 3) = 0 ∧ r3res (2 : ZMod 3) = 1 then (1 : ZMod 3) else 0)
      - (if r3res (0 : ZMod 3) = 0 ∧ r3res (1 : ZMod 3) = 1 then 1 else 0)
      - (if r3res (2 * 1 - 0 : ZMod 3) = 0 ∧ r3res (2 : ZMod 3) = 1 then 1 else 0)
      + (if r3res (2 * 2 - 0 : ZMod 3) = 0 ∧ r3res (2 * 2 - 1 : ZMod 3) = 1 then 1 else 0)
      = 0 at h0
    exact absurd h0 (by decide)

/-- `∂₂ ∘ ∂₃ = 0`, dual to `d₂ ∘ d₁ = 0`.
Catalogue: qt-def-quandle-homology. -/
theorem boundary₂_comp_boundary₃ (X : Type*) [Quandle X] : boundary₂ X ∘ₗ boundary₃ X = 0 := by
  refine Finsupp.lhom_ext fun p k => ?_
  obtain ⟨x, y, z⟩ := p
  rw [LinearMap.comp_apply, LinearMap.zero_apply, boundary₃, Finsupp.linearCombination_single,
    map_smul]
  convert smul_zero k using 2
  simp only [boundary₂, map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  rw [← Shelf.self_distrib]
  abel

/-- Degenerate case: `H₂^Q` of a one-element quandle vanishes (its one 2-chain is degenerate;
the rack homology `H₂^R` of the point is `ℤ`).
Catalogue: qt-def-quandle-homology. -/
theorem homology₂_subsingleton_of_unique (X : Type*) [Quandle X] [Unique X] :
    Subsingleton (homology₂ X) := by
  let : Unique (X × X) :=
    { default := (default, default), uniq := fun p => Prod.ext (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) }
  have h : ∀ z : LinearMap.ker (boundary₂ X), (Submodule.Quotient.mk z : homology₂ X) = 0 := by
    intro z
    rw [Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_sup_right ?_
    change (z : X × X →₀ ℤ) ∈ _
    rw [Finsupp.unique_single (z : X × X →₀ ℤ), ← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨default, rfl⟩)
  exact ⟨fun a b => Submodule.Quotient.induction_on _ a fun a =>
    Submodule.Quotient.induction_on _ b fun b => by rw [h a, h b]⟩

/-- The extension by the zero cocycle is the product `T(A) × X`:
`(a₁, x₁) ∗ (a₂, x₂) = (a₁, x₁ ∗ x₂)`.
Catalogue: qt-con-abelian-extension-of-a-quandle. -/
theorem abelianExtension_zero_act {X A : Type*} [Quandle X] [AddCommGroup A] (a₁ a₂ : A)
    (x₁ x₂ : X) : (show AbelianExtension (0 : cocycles₂ X A) from (a₂, x₂)) ◃
      (show AbelianExtension (0 : cocycles₂ X A) from (a₁, x₁)) =
      (show AbelianExtension (0 : cocycles₂ X A) from (a₁, x₂ ◃ x₁)) :=
  Prod.ext (add_zero a₁) rfl

/-- On `T_2`: in the extension by `χ_{(0,1)}`, `(0, 0) ∗ (5, 1) = (1, 0)`: the fibre
coordinate moves by `φ(x₁, x₂)` (not `φ(x₂, x₁)`, not `−φ`), so the extension is not the product.
Catalogue: qt-con-abelian-extension-of-a-quandle. -/
theorem abelianExtension_chi_act :
    (show AbelianExtension chiCocycle from ((5 : ℤ), t2 1)) ◃
      (show AbelianExtension chiCocycle from ((0 : ℤ), t2 0)) =
      (show AbelianExtension chiCocycle from ((1 : ℤ), t2 0)) :=
  Prod.ext (by change (0 : ℤ) + chi (t2 0) (t2 1) = 1; decide) rfl

end Quandle

namespace Quandle

variable (X : Type*) [Quandle X] (A : Type*) [AddCommGroup A]

/-- The trivial X-module `A`: every `x` acts as the identity of `A`. -/
def trivialQuandleModule : QuandleModule X A := ⟨fun _ => AddEquiv.refl A, fun _ _ _ => rfl⟩

omit [Quandle X] in
/-- Agreement: `C²_Q(X; A)` is `QuandleModule.cochains₂`.
Catalogue: qt-def-quandle-cochain-complex. -/
theorem cochains₂_eq_quandleModule_cochains₂ :
    cochains₂ X A = QuandleModule.cochains₂ X A :=
  AddSubgroup.ext fun _ => Iff.rfl

/-- Agreement: `d₁` is the twisted coboundary `d₁₂` of the trivial X-module `A`.
Catalogue: qt-def-quandle-coboundary-operator. -/
theorem coboundary₁_eq_d₁₂ :
    coboundary₁ (X := X) (A := A) = (trivialQuandleModule X A).d₁₂ :=
  AddMonoidHom.ext fun f => funext fun x => funext fun y => by
    change f x - f (y ◃ x) = f x + f y - f y - f (y ◃ x)
    rw [add_sub_cancel_right]

/-- Agreement: `d₂` is the twisted coboundary `d₂₃` of the trivial X-module `A`.
Catalogue: qt-def-quandle-coboundary-operator. -/
theorem coboundary₂_eq_d₂₃ :
    coboundary₂ (X := X) (A := A) = (trivialQuandleModule X A).d₂₃ :=
  AddMonoidHom.ext fun g => funext fun x => funext fun y => funext fun z => by
    change g x z - g x y - g (y ◃ x) z + g (z ◃ x) (z ◃ y) =
      g x z + g y z - g y z - g x y - g (y ◃ x) z + g (z ◃ x) (z ◃ y)
    rw [add_sub_cancel_right]

/-- Agreement: the quandle 2-cocycles are those of the trivial X-module `A`.
Catalogue: qt-def-quandle-cohomology. -/
theorem cocycles₂_eq_trivialQuandleModule_cocycles₂ :
    cocycles₂ X A = (trivialQuandleModule X A).cocycles₂ := by
  rw [cocycles₂, QuandleModule.cocycles₂, cochains₂_eq_quandleModule_cochains₂,
    coboundary₂_eq_d₂₃]

/-- Agreement: `H²_Q(X; A) ≅ HQ²(X; A)` for the trivial X-module `A` (`QuandleModule.H2`).
Catalogue: qt-def-quandle-cohomology. -/
theorem nonempty_cohomology₂_addEquiv_H2 :
    Nonempty (cohomology₂ X A ≃+ (trivialQuandleModule X A).H2) := by
  change Nonempty ((cocycles₂ X A ⧸ (coboundary₁ (X := X) (A := A)).range.addSubgroupOf
      (cocycles₂ X A)) ≃+ ((trivialQuandleModule X A).cocycles₂ ⧸
      (trivialQuandleModule X A).d₁₂.range.addSubgroupOf (trivialQuandleModule X A).cocycles₂))
  rw [cocycles₂_eq_trivialQuandleModule_cocycles₂, coboundary₁_eq_d₁₂]
  exact ⟨AddEquiv.refl _⟩

/-- Agreement: for `ψ = φ` as maps, the abelian extension by `φ` is isomorphic over `X` (by the
identity of `A × X`) to the extension `QuandleModule.Extension` of the trivial X-module by `ψ`.
Catalogue: qt-con-abelian-extension-of-a-quandle. -/
theorem exists_abelianExtension_shelfEquiv_extension {X A : Type*} [Quandle X] [AddCommGroup A]
    (φ : cocycles₂ X A) (ψ : (trivialQuandleModule X A).cocycles₂)
    (h : (ψ : X → X → A) = φ) :
    ∃ e : AbelianExtension φ ≃◃ (trivialQuandleModule X A).Extension ψ,
      (∀ p, e.toFun p = p) ∧
      ∀ p, QuandleModule.Extension.proj _ ψ (e.toFun p) = AbelianExtension.proj φ p :=
  ⟨{ toEquiv := Equiv.refl (A × X)
     map_act' := fun {q p} => Prod.ext (by
        change p.1 + (φ : X → X → A) p.2 q.2 = p.1 + q.1 - q.1 + (ψ : X → X → A) p.2 q.2
        rw [add_sub_cancel_right, h]) rfl }, fun _ => rfl, fun _ => rfl⟩

end Quandle

namespace Quandle

/-- Agreement: a representation of a quandle `X` in a fixed quandle `Y`, i.e. a map
`f : X → Y` with `f (x ∗ y) = f x ∗ f y` (`y ◃ x` here), is exactly a Mathlib `ShelfHom X Y`.
Catalogue: qt-def-representation. -/
theorem exists_shelfHom_coe_eq_iff {X Y : Type*} [Quandle X] [Quandle Y] (f : X → Y) :
    (∃ F : ShelfHom X Y, ⇑F = f) ↔ ∀ x y : X, f (x ◃ y) = f x ◃ f y :=
  ⟨fun ⟨F, hF⟩ _ _ => hF ▸ F.map_act, fun h => ⟨⟨f, h _ _⟩, rfl⟩⟩

/-- Agreement: a representation of a group `G` in a fixed group `H`, i.e. a map
`f : G → H` with `f (g * g') = f g * f g'`, is exactly a Mathlib `MonoidHom G H`.
Catalogue: qt-def-representation. -/
theorem exists_monoidHom_coe_eq_iff {G H : Type*} [Group G] [Group H] (f : G → H) :
    (∃ F : MonoidHom G H, ⇑F = f) ↔ ∀ g g' : G, f (g * g') = f g * f g' :=
  ⟨fun ⟨F, hF⟩ g g' => hF ▸ map_mul F g g', fun h => ⟨MonoidHom.mk' f h, rfl⟩⟩

end Quandle
