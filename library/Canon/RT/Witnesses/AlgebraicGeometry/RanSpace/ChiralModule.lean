import Canon.AlgebraicGeometry.RanSpace.ChiralModule
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

open CategoryTheory Polynomial

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.RanSpace.ChiralModule

/-- The algebra of modes `ℚ[t]` (a type synonym carrying the `t`-adic topology). -/
def Modes : Type := ℚ[X]

instance : CommRing Modes := inferInstanceAs (CommRing ℚ[X])

instance : Algebra ℚ Modes := inferInstanceAs (Algebra ℚ ℚ[X])

/-- The ideal `(t) ⊂ ℚ[t]`. -/
def tIdeal : Ideal Modes := Ideal.span {(X : ℚ[X])}

instance : TopologicalSpace Modes := tIdeal.adicTopology

instance : NonarchimedeanRing Modes := tIdeal.nonarchimedean

/-- A vector killed by `tⁿ` has open annihilator. -/
theorem isOpen_ann {M : Type} [AddCommGroup M] [Module Modes M] (m : M) (n : ℕ)
    (h : ∀ r ∈ tIdeal ^ n, r • m = 0) : IsOpen {r : Modes | r • m = 0} := by
  let H : AddSubgroup Modes :=
    (LinearMap.ker (LinearMap.toSpanSingleton Modes M m)).toAddSubgroup
  have hH : {r : Modes | r • m = 0} = (H : Set Modes) := by
    ext r; simp [H]
  rw [hH]
  refine AddSubgroup.isOpen_of_mem_nhds H (g := 0) ?_
  exact (tIdeal.hasBasis_nhds_zero_adic).mem_iff.2
    ⟨n, trivial, fun r hr => by simpa [H] using h r hr⟩

/-- The dual numbers `ℚ[t]/t²`. -/
abbrev DualNumbers : Type := Modes ⧸ tIdeal ^ 2

/-- The quotient map `ℚ[t] → ℚ[t]/t²`. -/
abbrev toDualNumbers : Modes →+* DualNumbers := Ideal.Quotient.mk _

theorem toDualNumbers_comp_algebraMap :
    toDualNumbers.comp (algebraMap ℚ Modes) = algebraMap ℚ DualNumbers :=
  (Ideal.Quotient.mkₐ ℚ (tIdeal ^ 2)).comp_algebraMap

/-- A `ℚ[t]/t²`-module, with `ℚ[t]` acting through the quotient, is a discrete `ℚ[t]`-module. -/
theorem isHeartModule_restrictScalars_toDualNumbers (V : ModuleCat.{0} DualNumbers) :
    WAlgebra.isHeartModule Modes ((ModuleCat.restrictScalars toDualNumbers).obj V) := fun m =>
  isOpen_ann m 2 fun r hr => by
    change toDualNumbers r • (m : V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_smul]

/-- `oblv : W–mod♥ → Vect_ℚ` for the modes `ℚ[t]`. -/
def oblvHeart : WAlgebra.ModHeart.{0} Modes ⥤ ModuleCat.{0} ℚ :=
  (WAlgebra.isHeartModule Modes).ι ⋙ ModuleCat.restrictScalars (algebraMap ℚ Modes)

/-- `Ψ : ModuleCat(ℚ[t]/t²) → Vect_ℚ`, the underlying vector space. -/
def forgetDualNumbers : ModuleCat.{0} DualNumbers ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.restrictScalars (algebraMap ℚ DualNumbers)

/-- The upgrade of the forgetful functor `Ψ : ModuleCat(ℚ[t]/t²) → Vect_ℚ` through
`oblv : W–mod♥ → Vect_ℚ` (modes `ℚ[t]`, `t`-adic topology): restriction of scalars along
`ℚ[t] → ℚ[t]/t²`, a `ℚ[t]/t²`-module being a discrete `ℚ[t]`-module on which `t` acts as it does
on the module (non-trivially on `ℚ[t]/t²` itself, `t_smul_one_ne_zero`).
See more: Raskin, W-algebras and Whittaker categories, §4.12, unnumbered (the structure; the model
is this file's).
Catalogue: rt-con-upgraded-functor-factorization-modules-w. -/
def upgradeDualNumbers : Functor.Upgrade forgetDualNumbers oblvHeart where
  functor := (WAlgebra.isHeartModule Modes).lift (ModuleCat.restrictScalars toDualNumbers)
    isHeartModule_restrictScalars_toDualNumbers
  iso := (ModuleCat.restrictScalarsComp' (algebraMap ℚ Modes) toDualNumbers _
      toDualNumbers_comp_algebraMap.symm).symm

/-- The mode `t ∈ ℚ[t]`. -/
def tModes : Modes := (X : ℚ[X])

/-- `X ∉ (X²)` in `ℚ[X]`. -/
theorem X_not_mem_span_X_sq : (X : ℚ[X]) ∉ (Ideal.span {(X : ℚ[X])} : Ideal ℚ[X]) ^ 2 := by
  intro h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have := (Polynomial.X_pow_dvd_iff.1 h) 1 (by norm_num)
  simp only [Polynomial.coeff_X_one, one_ne_zero] at this

/-- `t ∉ (t²)` in `ℚ[t]`. -/
theorem tModes_not_mem_tIdeal_sq : tModes ∉ tIdeal ^ 2 :=
  X_not_mem_span_X_sq

/-- In the upgrade, `t` acts non-trivially: `t • 1 ≠ 0` on the discrete module `ℚ[t]/t²`. -/
theorem t_smul_one_ne_zero : ∃ v : (upgradeDualNumbers.functor.obj
    (ModuleCat.of DualNumbers DualNumbers)).obj, tModes • v ≠ 0 := by
  refine ⟨(show DualNumbers from 1), ?_⟩
  change toDualNumbers tModes * 1 ≠ 0
  rw [mul_one, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact tModes_not_mem_tIdeal_sq

/-- The chiral module `ℚ[t]/tⁿ` at `x` (a discrete `ℚ[t]`-module). -/
def fiberModule (n : ℕ) : ChiralModuleCat.{0} Modes :=
  ⟨ModuleCat.of Modes (Modes ⧸ tIdeal ^ n), fun m => isOpen_ann m n fun r hr => by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right s _ hr⟩

/-- The quotient map `ℚ[t]/tᵃ → ℚ[t]/tᵇ` for `b ≤ a`. -/
def quotMap {a b : ℕ} (h : b ≤ a) : fiberModule a ⟶ fiberModule b :=
  ObjectProperty.homMk (ModuleCat.ofHom (Submodule.factor (Ideal.pow_le_pow_right h)))

/-- Pole orders: `n ↦ ℚ[t]/tⁿ` in `A-mod^ch_x`, with the quotient maps. -/
def poleFiber : ℕᵒᵈ ⥤ ChiralModuleCat.{0} Modes where
  obj n := fiberModule (OrderDual.ofDual n)
  map f := quotMap (leOfHom f)
  map_id a := by
    apply ObjectProperty.hom_ext
    ext x
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    ext x
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- Chiral algebras with a pole of order `n` at `x` and of order `m` at `y` (the pair `(n, m)`,
ordered as `ℕᵒᵈ × ℕᵒᵈ`: a map lowers both orders). -/
def PoleOrders : Type := ℕᵒᵈ × ℕᵒᵈ

instance : PartialOrder PoleOrders := inferInstanceAs (PartialOrder (ℕᵒᵈ × ℕᵒᵈ))

/-- The pole order at `x`. -/
def poleAtX : PoleOrders ⥤ ℕᵒᵈ := Monotone.functor (f := fun p : ℕᵒᵈ × ℕᵒᵈ => p.1) fun _ _ h => h.1

/-- The restriction `j^*` to `X - x`: it forgets the pole at `x` and keeps the pole at `y`. -/
def restrictPunctured : PoleOrders ⥤ ℕᵒᵈ :=
  Monotone.functor (f := fun p : ℕᵒᵈ × ℕᵒᵈ => p.2) fun _ _ h => h.2

/-- The chiral algebra `A = ℚ[t]` with no poles. -/
def noPoles : PoleOrders := (OrderDual.toDual 0, OrderDual.toDual 0)

/-- A pole of order `1` at `y`, and none at `x`. -/
def poleAtY : PoleOrders := (OrderDual.toDual 0, OrderDual.toDual 1)

/-- `poleAtY` maps to `noPoles` (its poles are lowered). -/
def poleAtYHom : restrictPunctured.obj poleAtY ⟶ restrictPunctured.obj noPoles :=
  homOfLE (show OrderDual.toDual 1 ≤ OrderDual.toDual 0 from Nat.zero_le 1)

/-- `(poleAtY, poleAtYHom)` is not a modification of `noPoles` at `x`: the pole at `y` is seen on
`X - x`. -/
theorem not_isModification_poleAtY :
    ¬ ChiralAlgebra.isModification restrictPunctured noPoles (CostructuredArrow.mk poleAtYHom) :=
  fun h => by
    obtain ⟨g, -⟩ := h.out
    have h' : OrderDual.toDual 0 ≤ OrderDual.toDual 1 := leOfHom g
    exact absurd (OrderDual.toDual_le_toDual.1 h') (by norm_num)

/-- The vacuum fibres over the modifications at `x` of `A = ℚ[t]` (no poles), taken in
`ℳ = A-mod^ch_x = ChiralModuleCat ℚ[t]` with `oblv` the underlying vector space: the modifications
are the chiral algebras with a pole of order `n` at `x` and none at `y` (`poleAtY` is excluded,
`not_isModification_poleAtY`), their fibres are `ℚ[t]/tⁿ` and their vacuum vectors are `1`;
`⸣lim⸣_n ℚ[t]/tⁿ` is the pro-projective generator of discrete `ℚ[t]`-modules.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.5, unnumbered
(the structure; the model is this file's).
Catalogue: rt-con-pro-projective-generator. -/
def vacuumFibersTwoPoints :
    ChiralAlgebra.VacuumFibers restrictPunctured noPoles ℚ (ChiralModuleCat.{0} Modes)
      (ChiralModuleCat.oblv ℚ Modes) where
  fiber := (ChiralAlgebra.isModification restrictPunctured _).ι ⋙ CostructuredArrow.proj _ _ ⋙
    poleAtX ⋙ poleFiber
  vacuum := ⟨fun M => (Submodule.Quotient.mk (1 : Modes) :
      Modes ⧸ tIdeal ^ OrderDual.ofDual M.obj.left.1), fun _ => rfl⟩

end RT.Witnesses.AlgebraicGeometry.RanSpace.ChiralModule

end
