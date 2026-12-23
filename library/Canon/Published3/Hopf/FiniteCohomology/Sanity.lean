import Canon.Published3.Hopf.FiniteCohomology
import Canon.Published3.Hopf.TotalCohomology.Sanity

/-!
# Tests for finite generation of the cohomology of a bialgebra

* Finite generation over classes is that of a module over any commutative algebra with generators
  that act as the classes.
* For the group of order two in characteristic two the cohomology of the trivial module is finitely
  generated over a class of degree two, and not over no class.
* Semisimple bialgebras have finitely generated cohomology, and so has the group of order two in
  characteristic two, where the cohomology of the trivial module has infinite dimension. The
  polynomials in infinitely many group-like variables do not have it.
-/

namespace Published3.FiniteCohomologySanity

open CategoryTheory Abelian DirectSum Bialgebra
open scoped ModuleCat

universe u v w

section General

variable {k : Type u} [Field k] {H : Type u} [Ring H] [Bialgebra k H] {V : ModuleCat.{u} H}

/-- Value. Composition with a class of degree `d` sends a class of degree `n` to the composite. -/
theorem composeClass_of {d : ℕ} (a : Ext.{u} (trivialModule k H) (trivialModule k H) d) (n : ℕ)
    (x : Ext.{u} (trivialModule k H) V n) :
    composeClass a V (DirectSum.of _ n x) = DirectSum.of _ (d + n) (a.comp x rfl) :=
  DirectSum.toModule_lof k n x

/-- Link. When a commutative algebra `R` acts on the cohomology, with generators that act as the
classes `χ`, finite generation over the classes is finite generation as an `R`-module. -/
theorem isFiniteOverClasses_iff {ι : Type v} {d : ι → ℕ}
    (χ : ∀ i, Ext.{u} (trivialModule k H) (trivialModule k H) (d i)) (R : Type w) [CommRing R]
    [Algebra k R] [Module R (TotalCohomology k V)] [IsScalarTower k R (TotalCohomology k V)]
    (r : ι → R) (hr : Algebra.adjoin k (Set.range r) = ⊤)
    (h : ∀ i (x : TotalCohomology k V), r i • x = composeClass (χ i) V x) :
    IsFiniteOverClasses χ V ↔ Module.Finite R (TotalCohomology k V) := by
  constructor
  · rintro ⟨s, hs, hN⟩
    have h1 := hN ((Submodule.span R s).restrictScalars k) Submodule.subset_span fun i x hx => by
      change composeClass (χ i) V x ∈ Submodule.span R s
      rw [← h]
      exact Submodule.smul_mem _ _ hx
    exact ⟨⟨hs.toFinset, by simpa using h1⟩⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, s.finite_toSet, fun N hsN hN => ?_⟩
    have h1 (a : R) : ∀ x ∈ N, a • x ∈ N := by
      have ha : a ∈ Algebra.adjoin k (Set.range r) := hr ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        intro x hx
        rw [h]
        exact hN i _ hx
      | algebraMap c =>
        intro x hx
        rw [algebraMap_smul]
        exact N.smul_mem c hx
      | add a b _ _ ha hb =>
        intro x hx
        rw [add_smul]
        exact N.add_mem (ha x hx) (hb x hx)
      | mul a b _ _ ha hb =>
        intro x hx
        rw [mul_smul]
        exact ha _ (hb x hx)
    let N' : Submodule R (TotalCohomology k V) := { N with smul_mem' := fun a x => h1 a x }
    have h2 : N' = ⊤ := top_unique (hs ▸ Submodule.span_le.2 hsN)
    exact eq_top_iff.2 fun x _ => show x ∈ N' from h2 ▸ Submodule.mem_top

/-- With no classes the cohomology is finitely generated when it is finite-dimensional. -/
theorem isFiniteOverClasses_iff_of_isEmpty {ι : Type v} [IsEmpty ι] {d : ι → ℕ}
    (χ : ∀ i, Ext.{u} (trivialModule k H) (trivialModule k H) (d i)) :
    IsFiniteOverClasses χ V ↔ Module.Finite k (TotalCohomology k V) :=
  isFiniteOverClasses_iff χ k (fun i => isEmptyElim i) (Subsingleton.elim _ _)
    fun i => isEmptyElim i

end General

section GroupOfOrderTwo

open ExtAlgebraSanity (TwoGroupAlgebra exists_bijective_aeval)

/-- Counterexample. For the group of order two in characteristic two the cohomology of the trivial
module is not finitely generated over no class. -/
theorem not_isFiniteOverClasses {ι : Type} [IsEmpty ι] {d : ι → ℕ} (χ : ∀ i, Ext.{0}
    (trivialModule (ZMod 2) TwoGroupAlgebra) (trivialModule (ZMod 2) TwoGroupAlgebra) (d i)) :
    ¬ IsFiniteOverClasses χ (trivialModule (ZMod 2) TwoGroupAlgebra) := fun h =>
  TotalCohomologySanity.not_finite_totalCohomology ((isFiniteOverClasses_iff_of_isEmpty χ).1 h)

/-- Example. For the group of order two in characteristic two the cohomology of the trivial module
is finitely generated over a class of degree two. -/
theorem exists_isFiniteOverClasses : ∃ χ : Ext.{0} (trivialModule (ZMod 2) TwoGroupAlgebra)
    (trivialModule (ZMod 2) TwoGroupAlgebra) 2,
      IsFiniteOverClasses (fun _ : Unit => χ) (trivialModule (ZMod 2) TwoGroupAlgebra) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_bijective_aeval
  let A := CohomologyAlgebra (ZMod 2) TwoGroupAlgebra
  let t : A := ExtAlgebra.of 1 x
  have key : ∀ z : A, composeClass (x.comp x rfl) (trivialModule (ZMod 2) TwoGroupAlgebra) z =
      z * (t * t) := by
    intro z
    have ht : t * t = ExtAlgebra.of 2 (x.comp x rfl) := ExtAlgebra.of_mul_of x x
    rw [ht]
    induction z using DirectSum.induction_on with
    | zero => exact (map_zero _).trans (zero_mul (_ : A)).symm
    | of n z =>
      have h : ∀ (m : ℕ) (hm : 2 + n = m), DirectSum.of (fun i => Ext.{0} (trivialModule (ZMod 2)
          TwoGroupAlgebra) (trivialModule (ZMod 2) TwoGroupAlgebra) i) (2 + n)
            ((x.comp x rfl).comp z rfl) = DirectSum.of _ m ((x.comp x rfl).comp z hm) := by
        rintro _ rfl
        rfl
      exact (composeClass_of _ n z).trans ((h _ _).trans (ExtAlgebra.of_mul_of z _).symm)
    | add y z hy hz =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans (add_mul (R := A) y z _).symm)
  refine ⟨x.comp x rfl, ({1, t} : Set A), (Set.finite_singleton t).insert 1, fun N hN h => ?_⟩
  let N' : Set A := {z | z ∈ N}
  have h1 : ∀ n, t ^ n ∈ N' ∧ t ^ (n + 1) ∈ N' := fun n => by
    induction n with
    | zero =>
      rw [pow_zero, zero_add, pow_one]
      exact ⟨hN (Set.mem_insert _ _), hN (Set.mem_insert_of_mem _ rfl)⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [pow_succ, pow_succ, mul_assoc, ← key]
      exact h () _ ih.1
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨p, rfl⟩ := hx.2 z
  rw [Polynomial.aeval_eq_sum_range]
  exact N.sum_mem fun n _ => N.smul_mem _ (h1 n).1

end GroupOfOrderTwo

section Degree

variable {k : Type u} [Field k] {H : Type u} [Ring H] [Bialgebra k H] {V : ModuleCat.{u} H}

/-- Classes of even degree act on the part of degree one by scalars. -/
theorem exists_component_composeClass {d : ℕ} (hd : Even d)
    (a : Ext.{u} (trivialModule k H) (trivialModule k H) d) : ∃ r : k, ∀ x : TotalCohomology k V,
      DirectSum.component k ℕ _ 1 (composeClass a V x) = r • DirectSum.component k ℕ _ 1 x := by
  rcases d with - | d
  · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
    obtain ⟨r, rfl⟩ := ExtAlgebraSanity.bijective_smul_id_trivialModule.2 f
    refine ⟨r, fun x => ?_⟩
    have h : composeClass (Ext.mk₀ (r • 𝟙 (trivialModule k H))) V = r • LinearMap.id := by
      refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun y => ?_
      have h0 : ∀ (m : ℕ) (hm : 0 + n = m),
          DirectSum.of (fun i => Ext.{u} (trivialModule k H) V i) (0 + n)
            ((Ext.mk₀ (r • 𝟙 (trivialModule k H))).comp y rfl) =
          DirectSum.of _ m ((Ext.mk₀ (r • 𝟙 (trivialModule k H))).comp y hm) := by
        rintro _ rfl
        rfl
      refine (composeClass_of _ n y).trans ((h0 n (zero_add n)).trans ?_)
      rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
      exact (DirectSum.lof k ℕ _ n).map_smul r y
    rw [h, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  · refine ⟨0, fun x => ?_⟩
    have h : DirectSum.component k ℕ _ 1 ∘ₗ composeClass a V = 0 := by
      refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun y => ?_
      refine (congrArg (DirectSum.component k ℕ _ 1) (composeClass_of a n y)).trans ?_
      exact DirectSum.of_eq_of_ne _ _ _ (by grind)
    exact (LinearMap.congr_fun h x).trans (zero_smul k _).symm

/-- When the cohomology of a module is finitely generated over classes of even degree, its part of
degree one is finite-dimensional. -/
theorem finite_ext_one {ι : Type v} {d : ι → ℕ} (hd : ∀ i, Even (d i))
    {χ : ∀ i, Ext.{u} (trivialModule k H) (trivialModule k H) (d i)}
    (h : IsFiniteOverClasses χ V) : Module.Finite k (Ext.{u} (trivialModule k H) V 1) := by
  obtain ⟨s, hs, hN⟩ := h
  let c : TotalCohomology k V →ₗ[k] Ext.{u} (trivialModule k H) V 1 := DirectSum.component k ℕ _ 1
  have h1 := hN ((Submodule.span k (c '' s)).comap c)
    (fun x hx => Submodule.subset_span (Set.mem_image_of_mem c hx)) fun i x hx => by
      obtain ⟨r, hr⟩ := exists_component_composeClass (V := V) (hd i) (χ i)
      change c (composeClass (χ i) V x) ∈ Submodule.span k (c '' s)
      rw [show c (composeClass (χ i) V x) = r • c x from hr x]
      exact Submodule.smul_mem _ r hx
  refine ⟨⟨(hs.image c).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine eq_top_iff.2 fun y _ => ?_
  have h2 : DirectSum.lof k ℕ (fun n => Ext.{u} (trivialModule k H) V n) 1 y ∈
    (Submodule.span k (c '' s)).comap c := h1 ▸ Submodule.mem_top
  exact (DirectSum.component.lof_self k 1 y : c _ = y) ▸ h2

end Degree

section Examples

variable {k : Type u} [Field k] {H : Type u} [Ring H] [Bialgebra k H]

/-- The invariant vectors of a finite-dimensional module form a finite-dimensional space. -/
theorem finite_hom (V : ModuleCat.{u} H) [Module.Finite k V] :
    Module.Finite k (trivialModule k H ⟶ V) := by
  let ev : (trivialModule k H ⟶ V) →ₗ[k] V :=
    { toFun := fun f => f.hom ((trivialModuleEquiv k H).symm 1)
      map_add' := fun f g => rfl
      map_smul' := fun r f => rfl }
  refine Module.Finite.of_injective ev fun f g h =>
    ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  have hc : c = algebraMap k H (trivialModuleEquiv k H c) • (trivialModuleEquiv k H).symm 1 :=
    (trivialModuleEquiv k H).injective ((trivialModuleEquiv_smul _ _).trans (by simp)).symm
  rw [hc]
  exact (f.hom.map_smul _ _).trans ((congrArg _ h).trans (g.hom.map_smul _ _).symm)

/-- Example. A bialgebra over which the trivial module is projective, such as a semisimple one, has
finitely generated cohomology. -/
theorem hasFiniteCohomology_of_projective [Projective (trivialModule k H)] :
    HasFiniteCohomology k H := by
  refine ⟨0, fun _ => 0, fun i => i.elim0, fun i => i.elim0, fun V hV => ?_⟩
  obtain ⟨e⟩ := TotalCohomologySanity.nonempty_totalCohomology_equiv_hom k V
  have := finite_hom (k := k) V
  exact (isFiniteOverClasses_iff_of_isEmpty _).2 (Module.Finite.equiv e.symm)

/-- Example. When the trivial module `k` is the quotient of a projective module by a copy of `k`,
the bialgebra has finitely generated cohomology: the square of the class of this extension is
enough. -/
theorem hasFiniteCohomology_of_shortExact {P : ModuleCat.{u} H} [Projective P]
    {i : trivialModule k H ⟶ P} {p : P ⟶ trivialModule k H} {w : i ≫ p = 0}
    (hS : (ShortComplex.mk i p w).ShortExact) : HasFiniteCohomology k H := by
  let T := trivialModule k H
  let a : Ext.{u} T T 1 := hS.extClass
  refine ⟨1, fun _ => 2, fun _ => a.comp a rfl, fun _ => even_two, fun V hV => ?_⟩
  have hsurj : ∀ (n m : ℕ) (h : 1 + n = m) (x : Ext.{u} T V m), ∃ y : Ext.{u} T V n,
      a.comp y h = x := fun n m h x => by
    obtain rfl : m = n + 1 := by omega
    exact Ext.contravariant_sequence_exact₃ hS V x
      (((Ext.mk₀ p).comp x (zero_add (n + 1))).eq_zero_of_projective) h
  have h0 : Module.Finite k (Ext.{u} T V 0) :=
    have := finite_hom (k := k) V
    Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
  have h1 : Module.Finite k (Ext.{u} T V 1) :=
    Module.Finite.of_surjective (Ext.precompOfLinear a k V (add_zero 1)) (hsurj 0 1 rfl)
  let L (n : ℕ) := DirectSum.lof k ℕ (fun n => Ext.{u} T V n) n
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.1 (Module.Finite.range (L 0))).sup
    (Module.Finite.iff_fg.1 (Module.Finite.range (L 1)))
  refine ⟨s, s.finite_toSet, fun N hN h => ?_⟩
  have hle := hs ▸ Submodule.span_le.2 hN
  have key : ∀ (n : ℕ) (x : Ext.{u} T V n), L n x ∈ N := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x
      obtain _ | _ | n := n
      · exact hle (Submodule.mem_sup_left ⟨x, rfl⟩)
      · exact hle (Submodule.mem_sup_right ⟨x, rfl⟩)
      · obtain ⟨y, rfl⟩ := hsurj (n + 1) (n + 2) (by omega) x
        obtain ⟨z, rfl⟩ := hsurj n (n + 1) (by omega) y
        have hcast : ∀ (m : ℕ) (hm : 2 + n = m), L (2 + n) ((a.comp a rfl).comp z rfl) =
            L m ((a.comp a rfl).comp z hm) := by
          rintro _ rfl
          rfl
        have e := h 0 _ (ih n (by omega) z)
        rw [show composeClass (a.comp a rfl) V (L n z) = _ from composeClass_of _ n z] at e
        rw [← Ext.comp_assoc a a z rfl (by omega) (by omega : 1 + 1 + n = n + 2)]
        exact hcast (n + 2) (by omega) ▸ e
  exact eq_top_iff.2 fun x _ => by
    induction x using DirectSum.induction_on with
    | zero => exact N.zero_mem
    | of n x => exact key n x
    | add x y hx hy => exact N.add_mem (hx trivial) (hy trivial)

end Examples

section GroupOfOrderTwo

open ExtAlgebraSanity (TwoGroupAlgebra counitHom invariantHom coeff_one zmod_two_facts)

/-- Example. The group of order two has finitely generated cohomology in characteristic two, where
that of the trivial module has infinite dimension. -/
theorem hasFiniteCohomology_twoGroupAlgebra : HasFiniteCohomology (ZMod 2) TwoGroupAlgebra := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := trivialModuleEquiv (ZMod 2) TwoGroupAlgebra
  let g : TwoGroupAlgebra := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
  have hgg : g * g = 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
    rfl
  have hcoord : ∀ y : TwoGroupAlgebra, ∃ r s : ZMod 2, y = r • 1 + s • g := fun y => by
    induction y using MonoidAlgebra.induction_on with
    | of a =>
      fin_cases a
      · exact ⟨1, 0, by simp; rfl⟩
      · exact ⟨0, 1, by simp [g]; rfl⟩
    | add y z hy hz =>
      obtain ⟨r, s, rfl⟩ := hy
      obtain ⟨r', s', rfl⟩ := hz
      exact ⟨r + r', s + s', by simp only [add_smul]; abel⟩
    | smul t y hy =>
      obtain ⟨r, s, rfl⟩ := hy
      exact ⟨t * r, t * s, by simp only [smul_add, smul_smul]⟩
  have hε : ∀ r s : ZMod 2, Coalgebra.counit (R := ZMod 2) (r • (1 : TwoGroupAlgebra) + s • g) =
      r + s := fun r s => by simp [g]
  have hν : ∀ y : TwoGroupAlgebra, y * (1 + g) = Coalgebra.counit (R := ZMod 2) y • (1 + g) :=
    fun y => by
      obtain ⟨r, s, rfl⟩ := hcoord y
      rw [hε]
      simp only [add_mul, mul_add, smul_mul_assoc, one_mul, mul_one, hgg, add_smul, smul_add]
      abel
  have hν0 : (1 + g : TwoGroupAlgebra) ≠ 0 := fun h => by
    have h1 := coeff_one 1 1
    rw [one_smul, one_smul, show 1 + MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 =
      (0 : TwoGroupAlgebra) from h] at h1
    exact zero_ne_one h1
  have : Projective (ModuleCat.of TwoGroupAlgebra TwoGroupAlgebra) :=
    (IsProjective.iff_projective _).1 Module.Projective.of_free
  refine hasFiniteCohomology_of_shortExact (i := invariantHom (1 + g) hν) (p := counitHom)
    (w := ModuleCat.hom_ext (LinearMap.ext fun c => ?_))
    (ShortComplex.ShortExact.mk' ?_ ?_ ?_)
  · have h0 : Coalgebra.counit (R := ZMod 2) (1 + g) = 0 := by
      have h1 := hε 1 1
      rwa [one_smul, one_smul] at h1
    change e.symm (Coalgebra.counit (R := ZMod 2) (e c • (1 + g))) = 0
    rw [map_smul, h0, smul_zero, map_zero]
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun y hy => ?_
    obtain ⟨r, s, rfl⟩ := hcoord y
    have hy' : r + s = 0 := (hε r s).symm.trans (e.symm.injective (hy.trans (map_zero _).symm))
    refine ⟨e.symm r, ?_⟩
    change e (e.symm r) • (1 + g) = _
    rw [LinearEquiv.apply_symm_apply, zmod_two_facts.1 r s hy', smul_add]
  · exact (ModuleCat.mono_iff_injective _).2 fun a b h =>
      e.injective (smul_left_injective _ hν0 h)
  · refine (ModuleCat.epi_iff_surjective _).2 fun c => ⟨e c • (1 : TwoGroupAlgebra), ?_⟩
    change e.symm (Coalgebra.counit (R := ZMod 2) (e c • (1 : TwoGroupAlgebra))) = c
    simp

end GroupOfOrderTwo

section ManyVariables

/-- The polynomials in infinitely many group-like variables. -/
abbrev ManyVariables : Type :=
  MonoidAlgebra ℚ (Multiplicative (ℕ →₀ ℕ))

/-- The derivative at one in the direction `φ`, with the value at one, as a dual number. -/
noncomputable def jet (φ : ℕ → ℚ) : ManyVariables →ₐ[ℚ] DualNumber ℚ :=
  MonoidAlgebra.lift ℚ _ _
    { toFun := fun m => 1 + TrivSqZeroExt.inr (m.toAdd.sum fun j a => a • φ j)
      map_one' := by simp
      map_mul' := fun m n => by
        rw [toAdd_mul, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), TrivSqZeroExt.inr_add]
        ring_nf
        simp }

/-- The first part of a jet is the value at one. -/
theorem fst_jet (φ : ℕ → ℚ) (h : ManyVariables) :
    TrivSqZeroExt.fst (jet φ h) = Coalgebra.counit (R := ℚ) h := by
  have h1 : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp (jet φ) = counitAlgHom ℚ ManyVariables :=
    MonoidAlgebra.lift _ _ _ |>.symm.injective (MonoidHom.ext fun m => by simp [jet])
  exact AlgHom.congr_fun h1 h

/-- A linear map from the kernel of the counit to the trivial module, given by a direction. -/
noncomputable def jetHom (φ : ℕ → ℚ) :
    ModuleCat.of ManyVariables (LinearMap.ker (ExtAlgebraSanity.counitHom (k := ℚ)
      (H := ManyVariables)).hom) ⟶ trivialModule ℚ ManyVariables :=
  ModuleCat.ofHom (X := LinearMap.ker (ExtAlgebraSanity.counitHom (k := ℚ)
      (H := ManyVariables)).hom) (Y := trivialModule ℚ ManyVariables)
    { toFun := fun i => (trivialModuleEquiv ℚ ManyVariables).symm (TrivSqZeroExt.snd (jet φ i.1))
      map_add' := fun i j => by simp
      map_smul' := fun h i => (trivialModuleEquiv ℚ ManyVariables).injective (by
        have hi : Coalgebra.counit (R := ℚ) i.1 = 0 :=
          (trivialModuleEquiv ℚ ManyVariables).symm.injective (i.2.trans (map_zero _).symm)
        refine Eq.trans ?_ (trivialModuleEquiv_smul _ _).symm
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        change TrivSqZeroExt.snd (jet φ (h * i.1)) = _
        rw [map_mul, TrivSqZeroExt.snd_mul, fst_jet, fst_jet, hi]
        simp) }

/-- Counterexample. Over the polynomials in infinitely many group-like variables the cohomology is
not finitely generated: the trivial module has too many self-extensions. -/
theorem not_hasFiniteCohomology : ¬ HasFiniteCohomology ℚ ManyVariables := by
  rintro ⟨n, d, χ, hd, h⟩
  let T := trivialModule ℚ ManyVariables
  let e := trivialModuleEquiv ℚ ManyVariables
  have h1 : Module.Finite ℚ (Ext.{0} T T 1) := finite_ext_one hd (h T (Module.Finite.equiv e.symm))
  let p : ModuleCat.of ManyVariables ManyVariables ⟶ T := ExtAlgebraSanity.counitHom
  let K := ModuleCat.of ManyVariables (LinearMap.ker p.hom)
  let i : K ⟶ ModuleCat.of ManyVariables ManyVariables :=
    ModuleCat.ofHom (LinearMap.ker p.hom).subtype
  have hS : (ShortComplex.mk i p (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.moduleCat_exact_iff _).2 fun y hy => ⟨⟨y, hy⟩, rfl⟩
    · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
    · refine (ModuleCat.epi_iff_surjective _).2 fun c => ⟨algebraMap ℚ ManyVariables (e c), ?_⟩
      change e.symm (Coalgebra.counit (R := ℚ) (algebraMap ℚ ManyVariables (e c))) = c
      simp
  let δ : (K ⟶ T) →ₗ[ℚ] Ext.{0} T T 1 :=
    Ext.precompOfLinear hS.extClass ℚ T (add_zero 1) ∘ₗ Ext.linearEquiv₀.symm.toLinearMap
  have hδ : Function.Injective δ := by
    refine (injective_iff_map_eq_zero δ).2 fun f hf => ?_
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS T (Ext.mk₀ f) (add_zero 1) hf
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀] at hx
    rw [← (Ext.mk₀_bijective _ _).1 hx]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h2 : Coalgebra.counit (R := ℚ) x.1 = 0 := e.symm.injective (x.2.trans (map_zero _).symm)
    have h3 : g.hom x.1 = x.1 • g.hom (1 : ManyVariables) :=
      (congrArg g.hom (mul_one x.1).symm).trans (g.hom.map_smul x.1 (1 : ManyVariables))
    refine e.injective ((congrArg e h3).trans ((trivialModuleEquiv_smul _ _).trans ?_))
    rw [h2, zero_mul]
    exact (map_zero e).symm
  have := Module.Finite.of_injective δ hδ
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℚ)
    (fun j : ℕ => jetHom (Pi.single j 1)) ?_
  have hK : ∀ j : ℕ, MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) 1 - 1 ∈
      LinearMap.ker p.hom := fun j => by
    change e.symm (Coalgebra.counit (R := ℚ) (MonoidAlgebra.single _ 1 - 1 : ManyVariables)) = 0
    simp
  let L : (K ⟶ T) →ₗ[ℚ] (ℕ → ℚ) :=
    { toFun := fun f j => e (f.hom ⟨_, hK j⟩)
      map_add' := fun f g => rfl
      map_smul' := fun r f => funext fun j => e.map_smul r (f.hom ⟨_, hK j⟩) }
  refine LinearIndependent.of_comp L ?_
  convert Pi.linearIndependent_single_one ℕ ℚ using 1
  funext j l
  change e (e.symm (TrivSqZeroExt.snd (jet (Pi.single j 1) (MonoidAlgebra.single _ 1 - 1)))) = _
  simp [jet]

end ManyVariables

end Published3.FiniteCohomologySanity
